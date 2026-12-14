/-
  SPDX-License-Identifier: MIT

  SV-COMP benchmark `XcspAllInterval009`: program and specification.

  Generated from an sv-benchmarks C verification task (`docs/PROVENANCE.md`);
  do not edit.  The task is `Holds spec program`: no run of `main`, from any
  entry state and for any `havoc` values, faults.  Imports only `LHL.Core`
  and `LHL.Notation`; well-formedness is checked in `XcspAllInterval009Wf.lean`.
  The source program's licence and copyright notice: `NOTICE` (svd).
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Svd.XcspAllInterval009

set_option maxRecDepth 100000

def mainBody : Cmd :=
  "svcomp.cond.0" ::= 0 ;;
  "svcomp.cond.1" ::= 0 ;;
  "svcomp.cond.2" ::= 0 ;;
  "svcomp.cond.3" ::= 0 ;;
  "svcomp.cond.4" ::= 0 ;;
  "svcomp.cond.5" ::= 0 ;;
  "svcomp.cond.6" ::= 0 ;;
  "svcomp.cond.7" ::= 0 ;;
  HAVOC "cond0" ;;
  "dummy" ::= 0 ;;
  HAVOC "N" ;;
  HAVOC "var0" ;;
  "var0" ::= (V "var0" + 2147483648) % 4294967296 - 2147483648 ;;
  IF (V "var0" >=? 0) ("svcomp.arg.0" ::= 1) ("svcomp.arg.0" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.0"] ;;
  IF (V "var0" <=? 8) ("svcomp.arg.1" ::= 1) ("svcomp.arg.1" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.1"] ;;
  HAVOC "var1" ;;
  "var1" ::= (V "var1" + 2147483648) % 4294967296 - 2147483648 ;;
  IF (V "var1" >=? 0) ("svcomp.arg.2" ::= 1) ("svcomp.arg.2" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.2"] ;;
  IF (V "var1" <=? 8) ("svcomp.arg.3" ::= 1) ("svcomp.arg.3" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.3"] ;;
  HAVOC "var2" ;;
  "var2" ::= (V "var2" + 2147483648) % 4294967296 - 2147483648 ;;
  IF (V "var2" >=? 0) ("svcomp.arg.4" ::= 1) ("svcomp.arg.4" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.4"] ;;
  IF (V "var2" <=? 8) ("svcomp.arg.5" ::= 1) ("svcomp.arg.5" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.5"] ;;
  HAVOC "var3" ;;
  "var3" ::= (V "var3" + 2147483648) % 4294967296 - 2147483648 ;;
  IF (V "var3" >=? 0) ("svcomp.arg.6" ::= 1) ("svcomp.arg.6" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.6"] ;;
  IF (V "var3" <=? 8) ("svcomp.arg.7" ::= 1) ("svcomp.arg.7" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.7"] ;;
  HAVOC "var4" ;;
  "var4" ::= (V "var4" + 2147483648) % 4294967296 - 2147483648 ;;
  IF (V "var4" >=? 0) ("svcomp.arg.8" ::= 1) ("svcomp.arg.8" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.8"] ;;
  IF (V "var4" <=? 8) ("svcomp.arg.9" ::= 1) ("svcomp.arg.9" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.9"] ;;
  HAVOC "var5" ;;
  "var5" ::= (V "var5" + 2147483648) % 4294967296 - 2147483648 ;;
  IF (V "var5" >=? 0) ("svcomp.arg.10" ::= 1) ("svcomp.arg.10" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.10"] ;;
  IF (V "var5" <=? 8) ("svcomp.arg.11" ::= 1) ("svcomp.arg.11" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.11"] ;;
  HAVOC "var6" ;;
  "var6" ::= (V "var6" + 2147483648) % 4294967296 - 2147483648 ;;
  IF (V "var6" >=? 0) ("svcomp.arg.12" ::= 1) ("svcomp.arg.12" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.12"] ;;
  IF (V "var6" <=? 8) ("svcomp.arg.13" ::= 1) ("svcomp.arg.13" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.13"] ;;
  HAVOC "var7" ;;
  "var7" ::= (V "var7" + 2147483648) % 4294967296 - 2147483648 ;;
  IF (V "var7" >=? 0) ("svcomp.arg.14" ::= 1) ("svcomp.arg.14" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.14"] ;;
  IF (V "var7" <=? 8) ("svcomp.arg.15" ::= 1) ("svcomp.arg.15" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.15"] ;;
  HAVOC "var8" ;;
  "var8" ::= (V "var8" + 2147483648) % 4294967296 - 2147483648 ;;
  IF (V "var8" >=? 0) ("svcomp.arg.16" ::= 1) ("svcomp.arg.16" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.16"] ;;
  IF (V "var8" <=? 8) ("svcomp.arg.17" ::= 1) ("svcomp.arg.17" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.17"] ;;
  HAVOC "var9" ;;
  "var9" ::= (V "var9" + 2147483648) % 4294967296 - 2147483648 ;;
  IF (V "var9" >=? 1) ("svcomp.arg.18" ::= 1) ("svcomp.arg.18" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.18"] ;;
  IF (V "var9" <=? 8) ("svcomp.arg.19" ::= 1) ("svcomp.arg.19" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.19"] ;;
  HAVOC "var10" ;;
  "var10" ::= (V "var10" + 2147483648) % 4294967296 - 2147483648 ;;
  IF (V "var10" >=? 1) ("svcomp.arg.20" ::= 1) ("svcomp.arg.20" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.20"] ;;
  IF (V "var10" <=? 8) ("svcomp.arg.21" ::= 1) ("svcomp.arg.21" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.21"] ;;
  HAVOC "var11" ;;
  "var11" ::= (V "var11" + 2147483648) % 4294967296 - 2147483648 ;;
  IF (V "var11" >=? 1) ("svcomp.arg.22" ::= 1) ("svcomp.arg.22" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.22"] ;;
  IF (V "var11" <=? 8) ("svcomp.arg.23" ::= 1) ("svcomp.arg.23" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.23"] ;;
  HAVOC "var12" ;;
  "var12" ::= (V "var12" + 2147483648) % 4294967296 - 2147483648 ;;
  IF (V "var12" >=? 1) ("svcomp.arg.24" ::= 1) ("svcomp.arg.24" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.24"] ;;
  IF (V "var12" <=? 8) ("svcomp.arg.25" ::= 1) ("svcomp.arg.25" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.25"] ;;
  HAVOC "var13" ;;
  "var13" ::= (V "var13" + 2147483648) % 4294967296 - 2147483648 ;;
  IF (V "var13" >=? 1) ("svcomp.arg.26" ::= 1) ("svcomp.arg.26" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.26"] ;;
  IF (V "var13" <=? 8) ("svcomp.arg.27" ::= 1) ("svcomp.arg.27" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.27"] ;;
  HAVOC "var14" ;;
  "var14" ::= (V "var14" + 2147483648) % 4294967296 - 2147483648 ;;
  IF (V "var14" >=? 1) ("svcomp.arg.28" ::= 1) ("svcomp.arg.28" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.28"] ;;
  IF (V "var14" <=? 8) ("svcomp.arg.29" ::= 1) ("svcomp.arg.29" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.29"] ;;
  HAVOC "var15" ;;
  "var15" ::= (V "var15" + 2147483648) % 4294967296 - 2147483648 ;;
  IF (V "var15" >=? 1) ("svcomp.arg.30" ::= 1) ("svcomp.arg.30" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.30"] ;;
  IF (V "var15" <=? 8) ("svcomp.arg.31" ::= 1) ("svcomp.arg.31" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.31"] ;;
  HAVOC "var16" ;;
  "var16" ::= (V "var16" + 2147483648) % 4294967296 - 2147483648 ;;
  IF (V "var16" >=? 1) ("svcomp.arg.32" ::= 1) ("svcomp.arg.32" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.32"] ;;
  IF (V "var16" <=? 8) ("svcomp.arg.33" ::= 1) ("svcomp.arg.33" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.33"] ;;
  "myvar0" ::= 1 ;;
  IF (V "var0" !=? V "var1") ("svcomp.arg.34" ::= 1) ("svcomp.arg.34" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.34"] ;;
  IF (V "var0" !=? V "var2") ("svcomp.arg.35" ::= 1) ("svcomp.arg.35" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.35"] ;;
  IF (V "var0" !=? V "var3") ("svcomp.arg.36" ::= 1) ("svcomp.arg.36" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.36"] ;;
  IF (V "var0" !=? V "var4") ("svcomp.arg.37" ::= 1) ("svcomp.arg.37" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.37"] ;;
  IF (V "var0" !=? V "var5") ("svcomp.arg.38" ::= 1) ("svcomp.arg.38" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.38"] ;;
  IF (V "var0" !=? V "var6") ("svcomp.arg.39" ::= 1) ("svcomp.arg.39" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.39"] ;;
  IF (V "var0" !=? V "var7") ("svcomp.arg.40" ::= 1) ("svcomp.arg.40" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.40"] ;;
  IF (V "var0" !=? V "var8") ("svcomp.arg.41" ::= 1) ("svcomp.arg.41" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.41"] ;;
  IF (V "var1" !=? V "var2") ("svcomp.arg.42" ::= 1) ("svcomp.arg.42" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.42"] ;;
  IF (V "var1" !=? V "var3") ("svcomp.arg.43" ::= 1) ("svcomp.arg.43" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.43"] ;;
  IF (V "var1" !=? V "var4") ("svcomp.arg.44" ::= 1) ("svcomp.arg.44" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.44"] ;;
  IF (V "var1" !=? V "var5") ("svcomp.arg.45" ::= 1) ("svcomp.arg.45" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.45"] ;;
  IF (V "var1" !=? V "var6") ("svcomp.arg.46" ::= 1) ("svcomp.arg.46" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.46"] ;;
  IF (V "var1" !=? V "var7") ("svcomp.arg.47" ::= 1) ("svcomp.arg.47" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.47"] ;;
  IF (V "var1" !=? V "var8") ("svcomp.arg.48" ::= 1) ("svcomp.arg.48" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.48"] ;;
  IF (V "var2" !=? V "var3") ("svcomp.arg.49" ::= 1) ("svcomp.arg.49" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.49"] ;;
  IF (V "var2" !=? V "var4") ("svcomp.arg.50" ::= 1) ("svcomp.arg.50" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.50"] ;;
  IF (V "var2" !=? V "var5") ("svcomp.arg.51" ::= 1) ("svcomp.arg.51" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.51"] ;;
  IF (V "var2" !=? V "var6") ("svcomp.arg.52" ::= 1) ("svcomp.arg.52" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.52"] ;;
  IF (V "var2" !=? V "var7") ("svcomp.arg.53" ::= 1) ("svcomp.arg.53" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.53"] ;;
  IF (V "var2" !=? V "var8") ("svcomp.arg.54" ::= 1) ("svcomp.arg.54" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.54"] ;;
  IF (V "var3" !=? V "var4") ("svcomp.arg.55" ::= 1) ("svcomp.arg.55" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.55"] ;;
  IF (V "var3" !=? V "var5") ("svcomp.arg.56" ::= 1) ("svcomp.arg.56" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.56"] ;;
  IF (V "var3" !=? V "var6") ("svcomp.arg.57" ::= 1) ("svcomp.arg.57" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.57"] ;;
  IF (V "var3" !=? V "var7") ("svcomp.arg.58" ::= 1) ("svcomp.arg.58" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.58"] ;;
  IF (V "var3" !=? V "var8") ("svcomp.arg.59" ::= 1) ("svcomp.arg.59" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.59"] ;;
  IF (V "var4" !=? V "var5") ("svcomp.arg.60" ::= 1) ("svcomp.arg.60" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.60"] ;;
  IF (V "var4" !=? V "var6") ("svcomp.arg.61" ::= 1) ("svcomp.arg.61" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.61"] ;;
  IF (V "var4" !=? V "var7") ("svcomp.arg.62" ::= 1) ("svcomp.arg.62" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.62"] ;;
  IF (V "var4" !=? V "var8") ("svcomp.arg.63" ::= 1) ("svcomp.arg.63" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.63"] ;;
  IF (V "var5" !=? V "var6") ("svcomp.arg.64" ::= 1) ("svcomp.arg.64" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.64"] ;;
  IF (V "var5" !=? V "var7") ("svcomp.arg.65" ::= 1) ("svcomp.arg.65" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.65"] ;;
  IF (V "var5" !=? V "var8") ("svcomp.arg.66" ::= 1) ("svcomp.arg.66" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.66"] ;;
  IF (V "var6" !=? V "var7") ("svcomp.arg.67" ::= 1) ("svcomp.arg.67" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.67"] ;;
  IF (V "var6" !=? V "var8") ("svcomp.arg.68" ::= 1) ("svcomp.arg.68" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.68"] ;;
  IF (V "var7" !=? V "var8") ("svcomp.arg.69" ::= 1) ("svcomp.arg.69" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.69"] ;;
  IF (V "var9" !=? V "var10") ("svcomp.arg.70" ::= 1) ("svcomp.arg.70" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.70"] ;;
  IF (V "var9" !=? V "var11") ("svcomp.arg.71" ::= 1) ("svcomp.arg.71" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.71"] ;;
  IF (V "var9" !=? V "var12") ("svcomp.arg.72" ::= 1) ("svcomp.arg.72" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.72"] ;;
  IF (V "var9" !=? V "var13") ("svcomp.arg.73" ::= 1) ("svcomp.arg.73" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.73"] ;;
  IF (V "var9" !=? V "var14") ("svcomp.arg.74" ::= 1) ("svcomp.arg.74" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.74"] ;;
  IF (V "var9" !=? V "var15") ("svcomp.arg.75" ::= 1) ("svcomp.arg.75" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.75"] ;;
  IF (V "var9" !=? V "var16") ("svcomp.arg.76" ::= 1) ("svcomp.arg.76" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.76"] ;;
  IF (V "var10" !=? V "var11") ("svcomp.arg.77" ::= 1) ("svcomp.arg.77" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.77"] ;;
  IF (V "var10" !=? V "var12") ("svcomp.arg.78" ::= 1) ("svcomp.arg.78" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.78"] ;;
  IF (V "var10" !=? V "var13") ("svcomp.arg.79" ::= 1) ("svcomp.arg.79" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.79"] ;;
  IF (V "var10" !=? V "var14") ("svcomp.arg.80" ::= 1) ("svcomp.arg.80" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.80"] ;;
  IF (V "var10" !=? V "var15") ("svcomp.arg.81" ::= 1) ("svcomp.arg.81" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.81"] ;;
  IF (V "var10" !=? V "var16") ("svcomp.arg.82" ::= 1) ("svcomp.arg.82" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.82"] ;;
  IF (V "var11" !=? V "var12") ("svcomp.arg.83" ::= 1) ("svcomp.arg.83" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.83"] ;;
  IF (V "var11" !=? V "var13") ("svcomp.arg.84" ::= 1) ("svcomp.arg.84" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.84"] ;;
  IF (V "var11" !=? V "var14") ("svcomp.arg.85" ::= 1) ("svcomp.arg.85" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.85"] ;;
  IF (V "var11" !=? V "var15") ("svcomp.arg.86" ::= 1) ("svcomp.arg.86" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.86"] ;;
  IF (V "var11" !=? V "var16") ("svcomp.arg.87" ::= 1) ("svcomp.arg.87" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.87"] ;;
  IF (V "var12" !=? V "var13") ("svcomp.arg.88" ::= 1) ("svcomp.arg.88" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.88"] ;;
  IF (V "var12" !=? V "var14") ("svcomp.arg.89" ::= 1) ("svcomp.arg.89" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.89"] ;;
  IF (V "var12" !=? V "var15") ("svcomp.arg.90" ::= 1) ("svcomp.arg.90" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.90"] ;;
  IF (V "var12" !=? V "var16") ("svcomp.arg.91" ::= 1) ("svcomp.arg.91" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.91"] ;;
  IF (V "var13" !=? V "var14") ("svcomp.arg.92" ::= 1) ("svcomp.arg.92" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.92"] ;;
  IF (V "var13" !=? V "var15") ("svcomp.arg.93" ::= 1) ("svcomp.arg.93" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.93"] ;;
  IF (V "var13" !=? V "var16") ("svcomp.arg.94" ::= 1) ("svcomp.arg.94" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.94"] ;;
  IF (V "var14" !=? V "var15") ("svcomp.arg.95" ::= 1) ("svcomp.arg.95" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.95"] ;;
  IF (V "var14" !=? V "var16") ("svcomp.arg.96" ::= 1) ("svcomp.arg.96" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.96"] ;;
  IF (V "var15" !=? V "var16") ("svcomp.arg.97" ::= 1) ("svcomp.arg.97" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.97"] ;;
  "var_for_abs" ::= V "var0" - V "var1" ;;
  IF (V "var_for_abs" >=? 0) (
    "svcomp.cond.0" ::= V "var_for_abs") (
    "svcomp.cond.0" ::= V "var_for_abs" * -1) ;;
  "var_for_abs" ::= V "svcomp.cond.0" ;;
  IF (V "var9" ==? V "var_for_abs") ("svcomp.arg.98" ::= 1) ("svcomp.arg.98" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.98"] ;;
  "var_for_abs" ::= V "var1" - V "var2" ;;
  IF (V "var_for_abs" >=? 0) (
    "svcomp.cond.1" ::= V "var_for_abs") (
    "svcomp.cond.1" ::= V "var_for_abs" * -1) ;;
  "var_for_abs" ::= V "svcomp.cond.1" ;;
  IF (V "var10" ==? V "var_for_abs") ("svcomp.arg.99" ::= 1) ("svcomp.arg.99" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.99"] ;;
  "var_for_abs" ::= V "var2" - V "var3" ;;
  IF (V "var_for_abs" >=? 0) (
    "svcomp.cond.2" ::= V "var_for_abs") (
    "svcomp.cond.2" ::= V "var_for_abs" * -1) ;;
  "var_for_abs" ::= V "svcomp.cond.2" ;;
  IF (V "var11" ==? V "var_for_abs") ("svcomp.arg.100" ::= 1) ("svcomp.arg.100" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.100"] ;;
  "var_for_abs" ::= V "var3" - V "var4" ;;
  IF (V "var_for_abs" >=? 0) (
    "svcomp.cond.3" ::= V "var_for_abs") (
    "svcomp.cond.3" ::= V "var_for_abs" * -1) ;;
  "var_for_abs" ::= V "svcomp.cond.3" ;;
  IF (V "var12" ==? V "var_for_abs") ("svcomp.arg.101" ::= 1) ("svcomp.arg.101" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.101"] ;;
  "var_for_abs" ::= V "var4" - V "var5" ;;
  IF (V "var_for_abs" >=? 0) (
    "svcomp.cond.4" ::= V "var_for_abs") (
    "svcomp.cond.4" ::= V "var_for_abs" * -1) ;;
  "var_for_abs" ::= V "svcomp.cond.4" ;;
  IF (V "var13" ==? V "var_for_abs") ("svcomp.arg.102" ::= 1) ("svcomp.arg.102" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.102"] ;;
  "var_for_abs" ::= V "var5" - V "var6" ;;
  IF (V "var_for_abs" >=? 0) (
    "svcomp.cond.5" ::= V "var_for_abs") (
    "svcomp.cond.5" ::= V "var_for_abs" * -1) ;;
  "var_for_abs" ::= V "svcomp.cond.5" ;;
  IF (V "var14" ==? V "var_for_abs") ("svcomp.arg.103" ::= 1) ("svcomp.arg.103" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.103"] ;;
  "var_for_abs" ::= V "var6" - V "var7" ;;
  IF (V "var_for_abs" >=? 0) (
    "svcomp.cond.6" ::= V "var_for_abs") (
    "svcomp.cond.6" ::= V "var_for_abs" * -1) ;;
  "var_for_abs" ::= V "svcomp.cond.6" ;;
  IF (V "var15" ==? V "var_for_abs") ("svcomp.arg.104" ::= 1) ("svcomp.arg.104" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.104"] ;;
  "var_for_abs" ::= V "var7" - V "var8" ;;
  IF (V "var_for_abs" >=? 0) (
    "svcomp.cond.7" ::= V "var_for_abs") (
    "svcomp.cond.7" ::= V "var_for_abs" * -1) ;;
  "var_for_abs" ::= V "svcomp.cond.7" ;;
  IF (V "var16" ==? V "var_for_abs") ("svcomp.arg.105" ::= 1) ("svcomp.arg.105" ::= 0) ;;
  CALL "assume" [V "svcomp.arg.105"] ;;
  FAIL

def assumeBody : Cmd :=
  ASSUME (V "cond" !=? 0)

def program : Program where
  ints := ["main.return"]
  arrays := []
  procs := [
    ("main", proc [] [("svcomp.cond.0" : Var), ("svcomp.cond.1" : Var), ("svcomp.cond.2" : Var), ("svcomp.cond.3" : Var), ("svcomp.cond.4" : Var), ("svcomp.cond.5" : Var), ("svcomp.cond.6" : Var), ("svcomp.cond.7" : Var), ("cond0" : Var), ("dummy" : Var), ("N" : Var), ("var0" : Var), ("svcomp.arg.0" : Var), ("svcomp.arg.1" : Var), ("var1" : Var), ("svcomp.arg.2" : Var), ("svcomp.arg.3" : Var), ("var2" : Var), ("svcomp.arg.4" : Var), ("svcomp.arg.5" : Var), ("var3" : Var), ("svcomp.arg.6" : Var), ("svcomp.arg.7" : Var), ("var4" : Var), ("svcomp.arg.8" : Var), ("svcomp.arg.9" : Var), ("var5" : Var), ("svcomp.arg.10" : Var), ("svcomp.arg.11" : Var), ("var6" : Var), ("svcomp.arg.12" : Var), ("svcomp.arg.13" : Var), ("var7" : Var), ("svcomp.arg.14" : Var), ("svcomp.arg.15" : Var), ("var8" : Var), ("svcomp.arg.16" : Var), ("svcomp.arg.17" : Var), ("var9" : Var), ("svcomp.arg.18" : Var), ("svcomp.arg.19" : Var), ("var10" : Var), ("svcomp.arg.20" : Var), ("svcomp.arg.21" : Var), ("var11" : Var), ("svcomp.arg.22" : Var), ("svcomp.arg.23" : Var), ("var12" : Var), ("svcomp.arg.24" : Var), ("svcomp.arg.25" : Var), ("var13" : Var), ("svcomp.arg.26" : Var), ("svcomp.arg.27" : Var), ("var14" : Var), ("svcomp.arg.28" : Var), ("svcomp.arg.29" : Var), ("var15" : Var), ("svcomp.arg.30" : Var), ("svcomp.arg.31" : Var), ("var16" : Var), ("svcomp.arg.32" : Var), ("svcomp.arg.33" : Var), ("myvar0" : Var), ("svcomp.arg.34" : Var), ("svcomp.arg.35" : Var), ("svcomp.arg.36" : Var), ("svcomp.arg.37" : Var), ("svcomp.arg.38" : Var), ("svcomp.arg.39" : Var), ("svcomp.arg.40" : Var), ("svcomp.arg.41" : Var), ("svcomp.arg.42" : Var), ("svcomp.arg.43" : Var), ("svcomp.arg.44" : Var), ("svcomp.arg.45" : Var), ("svcomp.arg.46" : Var), ("svcomp.arg.47" : Var), ("svcomp.arg.48" : Var), ("svcomp.arg.49" : Var), ("svcomp.arg.50" : Var), ("svcomp.arg.51" : Var), ("svcomp.arg.52" : Var), ("svcomp.arg.53" : Var), ("svcomp.arg.54" : Var), ("svcomp.arg.55" : Var), ("svcomp.arg.56" : Var), ("svcomp.arg.57" : Var), ("svcomp.arg.58" : Var), ("svcomp.arg.59" : Var), ("svcomp.arg.60" : Var), ("svcomp.arg.61" : Var), ("svcomp.arg.62" : Var), ("svcomp.arg.63" : Var), ("svcomp.arg.64" : Var), ("svcomp.arg.65" : Var), ("svcomp.arg.66" : Var), ("svcomp.arg.67" : Var), ("svcomp.arg.68" : Var), ("svcomp.arg.69" : Var), ("svcomp.arg.70" : Var), ("svcomp.arg.71" : Var), ("svcomp.arg.72" : Var), ("svcomp.arg.73" : Var), ("svcomp.arg.74" : Var), ("svcomp.arg.75" : Var), ("svcomp.arg.76" : Var), ("svcomp.arg.77" : Var), ("svcomp.arg.78" : Var), ("svcomp.arg.79" : Var), ("svcomp.arg.80" : Var), ("svcomp.arg.81" : Var), ("svcomp.arg.82" : Var), ("svcomp.arg.83" : Var), ("svcomp.arg.84" : Var), ("svcomp.arg.85" : Var), ("svcomp.arg.86" : Var), ("svcomp.arg.87" : Var), ("svcomp.arg.88" : Var), ("svcomp.arg.89" : Var), ("svcomp.arg.90" : Var), ("svcomp.arg.91" : Var), ("svcomp.arg.92" : Var), ("svcomp.arg.93" : Var), ("svcomp.arg.94" : Var), ("svcomp.arg.95" : Var), ("svcomp.arg.96" : Var), ("svcomp.arg.97" : Var), ("var_for_abs" : Var), ("svcomp.arg.98" : Var), ("svcomp.arg.99" : Var), ("svcomp.arg.100" : Var), ("svcomp.arg.101" : Var), ("svcomp.arg.102" : Var), ("svcomp.arg.103" : Var), ("svcomp.arg.104" : Var), ("svcomp.arg.105" : Var)] mainBody),
    ("assume", proc ["cond"] [] assumeBody)]
  main := "main"

/-! ## Specification -/

/-- Assertion safety: no precondition and no postcondition, so
`Holds spec program` says that no execution of `main` faults (a failed
`assert`, a division by zero, an out-of-bounds access, ...). -/
def spec : Spec where
  pre := fun _ => True
  post := fun _ _ => True

end LHL.Bench.Svd.XcspAllInterval009
