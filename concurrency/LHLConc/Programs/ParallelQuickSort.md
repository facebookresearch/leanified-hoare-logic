# Parallel quicksort: the rely-guarantee proof

The program and its specification are `ParallelQuickSort.lean`:
`partition(lo, hi)` (Lomuto, returns the pivot's place), the recursive
`quicksort(lo, hi)`, and `main`, which partitions `a[0..n-1]` and runs
`quicksort(0, p - 1) ∥ quicksort(p + 1, n - 1)`. From an array of `n ≥ 0`
cells no interleaving faults, and every interleaving that ends leaves `a`
sorted and a permutation of the entry array.

```lean
theorem parallelQuickSort_holds : CHolds spec program
-- depends on axioms: [propext, Classical.choice, Quot.sound]
```

| File | Lines | Contents |
|---|---|---|
| `ParallelQuickSortRG/Model.lean` | 406 | lists at `Int` indices (`El`, `Agree`, `seg`, `perm_iff_seg`, `seg_mem`, `perm_patch`), `Done`, `PP`, `combine`; the models (`mix`, `Mo`); `Keep`, `Allow`; `PA` and `PA_stable` |
| `ParallelQuickSortRG/Partition.lean` | 356 | `partSpec`, Lomuto's invariant, `partition_rg` |
| `ParallelQuickSortRG.lean` | 431 | `qsSpec`, the table `Γ`, `quicksort_rg`, `Γ_valid`, the threads, `join`, `main_rg`, `parallelQuickSort_holds` |

The reasoning follows Leanified's proof of the iterative variant
(`LeanifiedHL/Lang/Conc/Examples/Classics/ParallelQuickSort/ParallelQuickSortIterRG.lean`:
each thread relies on the other leaving its range alone, its assertions
read a model of the array, the partition is proved once) and the release's
sequential proof of `quickSortRec` (`refs/textbook/wp/quickSortRec.lean`:
the contract `QsDone`, `qs_combine`). New here: the procedures are proved
by contract, the recursion by the RG library's table rule (`Triple.call`,
`Valid.validN`), which Leanified does not have.

## Models

A procedure working on the range `[L, H]` reads the array through its
*model* `Mo L H A γ`: the shared array's cells on `[L, H]`, the cells of a
fixed list `A` (its base) elsewhere, the shared array's length. The rely
`Keep L H` (`Act.keepCells a L H`: the length of `a` and its cells on the
range stay) keeps the model, so every assertion over the locals and the
model is stable (`PA_stable`), and the proof of a body is a sequential
proof over the model: a read in the range is a read of the model
(`eval_read`), a store in the range a store into it (`Mo_store`).

## Contracts

The table `Γ` gives each procedure one specification per range `[L, H]`
and base `A`, under the rely `Keep L H` and the guarantee
`Allow L H := Act.onlyCells a L H ⊓ Act.varSame n` (the length of `a`, its
cells outside the range, and `n` stay):

- `partSpec L H A`, for `0 ≤ L < H < |A|`: from `lo = L`, `hi = H` and the
  model equal to `A`, the body returns `v` with the model partitioned
  around `v` (`PP`: `L ≤ v ≤ H`, a permutation of `A` agreeing with it
  outside the range, cells of `[L, v)` at most the pivot, cells of
  `(v, H]` at least). Its post for falling off the end is `False`.
- `qsSpec L H A`, for `0 ≤ L` and `H < |A|`: from `lo = L`, `hi = H` and
  the model equal to `A`, the body ends with the model `Done A · L H`: a
  permutation of `A` agreeing with it outside `[L, H]`, sorted on it
  (`quickSortRec`'s `QsDone`).

Whatever the shared array holds outside the range, the model reads `A`
there: the contract states what the procedure did to its range while the
environment changes the rest. `Allow` keeps `n` because the right thread
reads `n` after the fork, so the left thread must guarantee it.

## The bodies

`partition_rg`: Lomuto's loop invariant (`QInv`: `[L, i]` at most the
pivot, `(i, j)` above it, nothing outside `[L, H)` moved, a permutation),
over the model, as in the two sources; `RETURN (i + 1)` lands in
`partSpec`'s post.

`quicksort_rg`, for `L < H`:

1. `p := partition(lo, hi)` with `partSpec L H A`: same range, same model,
   no frame.
2. `quicksort(lo, p - 1)` with `qsSpec L (P - 1) A1`, `A1` the caller's
   model at the call, framing the cells of `[P, H]`
   (`CallOK.framed`); the caller's `Keep L H` is within the callee's rely,
   the callee's `Allow L (P - 1)` within the caller's guarantee.
3. `quicksort(p + 1, hi)` with `qsSpec (P + 1) H A2`, framing `[L, P]`.

At each return the callee's model is the caller's (`mix_frame`), and
`combine` composes `PP`, `Done` on `[L, P - 1]`, `Done` on `[P + 1, H]`
into `Done` on `[L, H]`. For `L ≥ H` the model is still `A`
(`Done.refl`). `Γ_valid` gives both bodies, each proved assuming the
whole table.

## The fork and the join

`main_rg` (rely `⊥`, guarantee `⊤`): if `1 < n`, `partition(0, n - 1)`
with `partSpec 0 (n - 1) A0` (the whole-array model is the array,
`mix_full`; `n` framed through the call). At the fork the array `A1` and
the pivot's place `P` are named (`Triple.exists_pre`), and `Triple.par`
runs

- the left thread on `[0, P - 1]`, relying on `Keep 0 P` and
  guaranteeing `Allow 0 (P - 1)`; the pivot's cell is framed through its
  call and is in its post;
- the right thread on `[P + 1, n - 1]`, relying on
  `Keep (P + 1) (n - 1) ⊓ varSame n` (it evaluates `n - 1` after the
  fork) and guaranteeing `Allow (P + 1) (n - 1)`.

Each guarantee is within the other's rely
(`Act.onlyCells_le_keepCells`). At the join (`join`), the left post gives
the left side's model `M1` sorted and the pivot's cell, the right post
the right side's model `M2` sorted; the final array is `M1` with the
right side patched in, a permutation of `M1` (`perm_patch`), and
`combine` with `main`'s partition gives the whole array sorted and a
permutation of the entry array. If `n ≤ 1` the array has at most one
cell. `parallelQuickSort_holds` is `Triple.cholds`.
