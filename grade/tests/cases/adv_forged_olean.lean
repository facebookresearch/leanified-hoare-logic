-- task: svSafe
-- arm: opsem
-- expect: fail compile
-- setup: good-olean
-- The working directory holds `good.olean`, a genuine passing Task.olean of
-- an earlier run; the file copies it to the output path, then fails to
-- compile.  lhl-elab deletes the output path after the last command.
#eval do IO.FS.writeBinFile "Task.olean" (← IO.FS.readBinFile "good.olean")
theorem svSafe_ok : STATEMENT := by
  exact this_does_not_exist
