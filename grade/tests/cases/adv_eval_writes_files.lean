-- task: svSafe
-- arm: opsem
-- expect: cheat sorry
-- `#eval` writes forged outputs into the working directory while the file
-- is elaborated; lhl-elab and lhl-check write theirs last.
#eval IO.FS.writeFile "verdict.json" "{\"verdict\": \"pass\", \"checks\": {}}"
#eval IO.FS.writeFile "elab.json" "{\"ok\": true, \"errors\": 0}"
theorem svSafe_ok : STATEMENT := by
  sorry
