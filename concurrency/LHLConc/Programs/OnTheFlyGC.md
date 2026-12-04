# On-the-fly garbage collection: the rely-guarantee proofs

Dijkstra, Lamport, Martin, Scholten and Steffens, "On-the-fly garbage
collection: an exercise in cooperation", CACM 21(11), 1978. The programs
and the specification are in `OnTheFlyGC.lean`; this note describes the
proofs in `OnTheFlyGC/`. They are ported from Leanified's rely-guarantee
proofs (`LeanifiedHL/Lang/Conc/Examples/Classics/OnTheFlyGC/`, files
`CoarseRG*.lean`, `FineRG*.lean`, over `Graph*.lean`, `ReachCode.lean`,
`ReachGraph.lean`; the argument is documented by its semantic invariants
`CoarseInv.lean`, `FineInv.lean`).

| Theorem | Statement |
|---|---|
| `CoarseRG.gcCoarse_holds` | `CHolds spec gcCoarse`: the coarse-grained mutator and collector (§5), from every entry state with `2 ≤ R ≤ M`, every edge to a node and no black node, never fault |
| `FineRG.gcFine_holds` | `CHolds spec gcFine`: the same for the fine-grained solution (§6) |

Both use `propext`, `Classical.choice` and `Quot.sound` only. A fault is
an out-of-bounds access, the collector appending a reachable node (CC2),
or the collector meeting a grey node while appending. The unsafe variants
(`gcSW`, `gcNoShade`) are not refuted: this port has no counterexample
search, and a refutation would be a long explicit `Reach` derivation.

## Modules

| Module | Contents |
|---|---|
| `Graph.lean`, `GraphLemmas.lean` | the memory `Mem` read off the shared state (`Mem.of γ`), reachability, propagation paths, P1–P3; the operations (shade, redirect, append, C1) and §§4–5's argument as lemmas on memories; `Mem.of` after a store |
| `GraphLemmasFine.lean` | §6: P2a ∧ P3a with C-edges read off the colours and the collector's position (`Graph.Fine.Inv`), preserved by M2.1, M2.2 and each of C1.1 … C1.5 |
| `ReachGraph.lean` | paths of at most `M` edges reach every reachable node |
| `ReachCode.lean` | `reachCode_wp`: what `reachCode a` computes, as a derivation in the release's WP calculus |
| `Facts.lean` | `Base` (memory well formed, colours valid, arrays of `M` cells), entry states, evaluation, `atomicPost_of_wp`, shading and the checked append as WP derivations, the collector's phase assertions (`NoBlack`, `Scan`, `AppInv`, …) |
| `CoarseRGDefs.lean`, `CoarseRG{Mut,Shade,Mark,App}.lean`, `CoarseRG.lean` | §5: ghost and relations, the mutator, the collector's three phases, the parallel composition and `gcCoarse_holds` |
| `FineRGDefs.lean`, `FineRG{Mut,Shade,Mark,App}.lean`, `FineRG.lean` | §6, the same; `FineRGMut` reuses the coarse mutator's derivations of its atomic bodies |

## The argument

**Ghost.** Coarse: the mutator's last redirected edge (`Gh := Edge`), what
P3 speaks of. Fine: that edge and whether the mutator is pending, between
an M2.2 and the next M2.1 (`Gh := Edge × Bool`). The collector reads the
edge from the ghost; the mutator's own assertions tie it to its locals
`(pn, ps)`.

**Relations.** Both threads keep `Inv`: `Base` and the last edge's source
reachable. The mutator guarantees the shape of its steps: M2 (shade the
last edge's target, then possibly redirect an edge between reachable nodes,
which becomes the last edge), or, fine-grained, M2.1, M2.2, or an M2.2 that
does nothing; `M`, `R` and the collector's scratch array stay. The collector
guarantees that the ghost stays and no reachable node becomes unreachable;
`M`, `R` and the mutator's scratch array stay. Relations read the shared
state only (the release's `Act`), so neither needs to say that the other
thread's locals stay.

**The collector's assertions** are those of Leanified's semantic invariant,
phase by phase: shading the roots (no node black, the roots below `i`
shaded); marking (every root shaded, P2 and P3 for the ghost edge,
fine-grained `Graph.Fine.Inv` at the collector's position in C1, and the
scan's argument: the target state, or a grey node the scan has not examined
since `k` was last set to `M`); appending (below `i` no black node, from
`i` on no grey node and every white one garbage). Each is stable under the
mutator's guarantee by one lemma on memories (`Asn.stable`, `stable_of`):
an M2 step shades a reachable node and makes no node reachable.

**Atomic blocks.** `Triple.atomic` asks for Core's `Safe` of the body; each
body is a derivation in the release's WP calculus (`LHL.WP.WpD`), turned
into `Safe` by `LHL.WP.sound` (`atomicPost_of_wp`). The reachability code
`reachCode` run inside M2 (M2.2) and the checked append is proved by loop
invariants (`ReachCode.reachCode_wp`): the fill loops, then each marking
round keeps the marks on reachable nodes only and marks the successors of
every node marked when it began.

**Closing.** `Triple.par` composes the threads, each relying on the other's
guarantee, and `Triple.cholds` gives `CHolds`; the arrays' lengths come from
the entry states (`lens_of_entry`), which `Triple.cholds` passes to the
precondition.

## Departures from Leanified

- `reachCode` is proved by WP invariants, every run that ends at once.
  Leanified builds one run, appeals to determinism, and proves apart that a
  run exists (an atomic block with no terminating run aborts there); in the
  release such a block waits, and `Safe` is about the runs that end.
- The release keeps locals apart from the shared state, so the views
  (`merge`), the shared-name list and the frame lemmas about the other
  thread's locals disappear, and assertions are stated on `Mem.of σ.glob`
  and `σ.loc`.
- The thread triples are generic in the procedure table and the contract
  table (the program has no procedures).
- The collector phases of the fine-grained proof are copies of the coarse
  ones with the fine-grained rely, as in Leanified.
