/-
  SPDX-License-Identifier: Apache-2.0

  SV-COMP benchmark `EcaProblem02Label15`: program and specification.

  Generated from an sv-benchmarks C verification task (`docs/PROVENANCE.md`);
  do not edit.  The task is `Holds spec program`: no run of `main`, from any
  entry state and for any `havoc` values, faults.  Imports only `LHL.Core`
  and `LHL.Notation`; well-formedness is checked in `EcaProblem02Label15Wf.lean`.
  The source program's licence and copyright notice: `NOTICE` (svd).
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Svd.EcaProblem02Label15

def mainBody : Cmd :=
  G "a" ::= 1 ;;
  G "e" ::= 5 ;;
  G "d" ::= 4 ;;
  G "f" ::= 6 ;;
  G "c" ::= 3 ;;
  G "u" ::= 21 ;;
  G "v" ::= 22 ;;
  G "w" ::= 23 ;;
  G "x" ::= 24 ;;
  G "y" ::= 25 ;;
  G "z" ::= 26 ;;
  G "a25" ::= 0 ;;
  G "a11" ::= 0 ;;
  G "a28" ::= 7 ;;
  G "a19" ::= 1 ;;
  G "a21" ::= 1 ;;
  G "a17" ::= 8 ;;
  "output" ::= -1 ;;
  WHILE (1 !=? 0) (
    HAVOC "input" ;;
    "input" ::= (V "input" + 2147483648) % 4294967296 - 2147483648 ;;
    WHEN (V "input" !=? 1 &&? V "input" !=? 3 &&? V "input" !=? 4 &&? V "input" !=? 5 &&? V "input" !=? 6) (
      G "main.return" ::= -2 ;;
      RET) ;;
    CALL "calculate_output" [V "input"] ;;
    "output" ::= G "calculate_output.return")

def calculate_outputBody : Cmd :=
  IF (G "a11" !=? 1 &&? (G "a19" ==? 1 &&? (V "input" ==? 4 &&? (G "a25" !=? 1 &&? G "a28" ==? 8 ||? G "a25" ==? 1 &&? G "a28" ==? 9))) &&? G "a21" ==? 1 &&? G "a17" ==? 8) (
    G "a28" ::= 9 ;;
    G "a11" ::= 1 ;;
    G "a25" ::= 1 ;;
    G "calculate_output.return" ::= -1 ;;
    RET) (
    IF (G "a17" ==? 8 &&? (G "a11" !=? 1 &&? (G "a21" ==? 1 &&? V "input" ==? 6) &&? G "a28" ==? 7 &&? G "a19" ==? 1 &&? G "a25" !=? 1)) (
      G "a28" ::= 10 ;;
      G "calculate_output.return" ::= 22 ;;
      RET) (
      IF (G "a21" ==? 1 &&? (G "a19" ==? 1 &&? ((G "a25" ==? 1 ||? G "a25" !=? 1) &&? V "input" ==? 3 &&? G "a17" ==? 9 &&? G "a11" ==? 1 &&? G "a28" ==? 9))) (
        G "a28" ::= 7 ;;
        G "a25" ::= 1 ;;
        G "calculate_output.return" ::= 22 ;;
        RET) (
        IF (G "a28" ==? 9 &&? (G "a19" !=? 1 &&? (G "a21" ==? 1 &&? (V "input" ==? 4 &&? G "a25" !=? 1 &&? G "a11" !=? 1 &&? G "a17" ==? 8)))) (
          G "a25" ::= 1 ;;
          G "a19" ::= 1 ;;
          G "a11" ::= 1 ;;
          G "calculate_output.return" ::= -1 ;;
          RET) (
          IF (G "a17" ==? 8 &&? (V "input" ==? 1 &&? (G "a25" ==? 1 ||? G "a25" !=? 1) &&? G "a11" !=? 1 &&? G "a19" ==? 1) &&? G "a21" ==? 1 &&? G "a28" ==? 10) (
            G "a25" ::= 0 ;;
            G "calculate_output.return" ::= -1 ;;
            RET) (
            IF (G "a19" ==? 1 &&? (G "a25" !=? 1 &&? (G "a21" ==? 1 &&? (V "input" ==? 1 &&? G "a17" ==? 8 &&? G "a11" !=? 1 &&? G "a28" ==? 7)))) (
              G "a28" ::= 11 ;;
              G "a25" ::= 1 ;;
              G "calculate_output.return" ::= 26 ;;
              RET) (
              IF (G "a19" !=? 1 &&? (V "input" ==? 1 &&? (G "a25" ==? 1 &&? G "a28" ==? 7 ||? G "a28" ==? 7 &&? G "a25" !=? 1 ||? G "a25" ==? 1 &&? G "a28" ==? 8)) &&? G "a21" ==? 1 &&? G "a17" ==? 8 &&? G "a11" !=? 1) (
                G "a28" ::= 7 ;;
                G "a11" ::= 1 ;;
                G "a25" ::= 0 ;;
                G "calculate_output.return" ::= -1 ;;
                RET) (
                IF (G "a19" ==? 1 &&? (V "input" ==? 1 &&? (G "a25" ==? 1 &&? G "a28" ==? 8 ||? (G "a28" ==? 7 &&? G "a25" ==? 1 ||? G "a28" ==? 7 &&? G "a25" !=? 1)) &&? G "a11" ==? 1 &&? G "a21" ==? 1 &&? G "a17" ==? 9)) (
                  G "a28" ::= 11 ;;
                  G "a17" ::= 7 ;;
                  G "a11" ::= 0 ;;
                  G "a25" ::= 1 ;;
                  G "calculate_output.return" ::= 22 ;;
                  RET) (
                  IF (G "a19" ==? 1 &&? (G "a17" ==? 8 &&? (V "input" ==? 6 &&? (G "a25" !=? 1 &&? G "a28" ==? 8 ||? G "a25" ==? 1 &&? G "a28" ==? 9) &&? G "a11" !=? 1) &&? G "a21" ==? 1)) (
                    G "a28" ::= 10 ;;
                    G "a25" ::= 0 ;;
                    G "calculate_output.return" ::= 22 ;;
                    RET) (
                    IF (G "a11" !=? 1 &&? (G "a21" ==? 1 &&? (V "input" ==? 1 &&? (G "a28" ==? 8 &&? G "a25" !=? 1 ||? G "a25" ==? 1 &&? G "a28" ==? 9)) &&? G "a19" !=? 1 &&? G "a17" ==? 8)) (
                      G "a28" ::= 7 ;;
                      G "a25" ::= 0 ;;
                      G "a11" ::= 1 ;;
                      G "calculate_output.return" ::= -1 ;;
                      RET) (
                      IF (G "a19" !=? 1 &&? (G "a17" ==? 8 &&? (G "a25" ==? 1 &&? V "input" ==? 3) &&? G "a28" ==? 10 &&? G "a11" !=? 1 &&? G "a21" ==? 1)) (
                        IF (G "a19" ==? 1) (
                          SKIP) (
                          G "a19" ::= 1 ;;
                          G "a28" ::= 8) ;;
                        G "calculate_output.return" ::= 26 ;;
                        RET) (
                        IF (G "a19" !=? 1 &&? (G "a21" ==? 1 &&? ((G "a25" ==? 1 &&? G "a28" ==? 8 ||? (G "a28" ==? 7 &&? G "a25" ==? 1 ||? G "a28" ==? 7 &&? G "a25" !=? 1)) &&? V "input" ==? 4)) &&? G "a11" !=? 1 &&? G "a17" ==? 8) (
                          IF (G "a28" ==? 10) (
                            G "a28" ::= 7 ;;
                            G "a25" ::= 1) (
                            G "a28" ::= 8 ;;
                            G "a25" ::= 0) ;;
                          G "calculate_output.return" ::= 22 ;;
                          RET) (
                          IF (G "a17" ==? 8 &&? (G "a21" ==? 1 &&? (G "a25" ==? 1 &&? (G "a19" ==? 1 &&? (G "a11" !=? 1 &&? (G "a28" ==? 11 &&? V "input" ==? 3)))))) (
                            G "a28" ::= 10 ;;
                            G "a25" ::= 0 ;;
                            G "calculate_output.return" ::= -1 ;;
                            RET) (
                            IF (G "a28" ==? 9 &&? (G "a19" !=? 1 &&? (V "input" ==? 3 &&? G "a11" !=? 1 &&? G "a17" ==? 8) &&? G "a25" !=? 1 &&? G "a21" ==? 1)) (
                              G "a28" ::= 10 ;;
                              G "a19" ::= 1 ;;
                              G "calculate_output.return" ::= 22 ;;
                              RET) (
                              IF (G "a11" !=? 1 &&? (G "a28" ==? 11 &&? (G "a25" ==? 1 &&? (V "input" ==? 1 &&? G "a19" ==? 1)) &&? G "a17" ==? 8) &&? G "a21" ==? 1) (
                                G "a17" ::= 7 ;;
                                G "a25" ::= 0 ;;
                                G "a11" ::= 1 ;;
                                G "a28" ::= 10 ;;
                                G "a19" ::= 0 ;;
                                G "calculate_output.return" ::= -1 ;;
                                RET) (
                                IF (G "a11" ==? 1 &&? ((G "a25" ==? 1 &&? G "a28" ==? 8 ||? (G "a25" ==? 1 &&? G "a28" ==? 7 ||? G "a25" !=? 1 &&? G "a28" ==? 7)) &&? V "input" ==? 6 &&? G "a19" ==? 1 &&? G "a17" ==? 9) &&? G "a21" ==? 1) (
                                  G "a17" ::= 8 ;;
                                  G "a25" ::= 0 ;;
                                  G "a19" ::= 0 ;;
                                  G "a28" ::= 11 ;;
                                  G "a11" ::= 0 ;;
                                  G "calculate_output.return" ::= 23 ;;
                                  RET) (
                                  IF (G "a17" ==? 8 &&? (G "a21" ==? 1 &&? (G "a11" !=? 1 &&? (G "a19" !=? 1 &&? ((G "a25" !=? 1 &&? G "a28" ==? 8 ||? G "a25" ==? 1 &&? G "a28" ==? 9) &&? V "input" ==? 3))))) (
                                    G "a28" ::= 10 ;;
                                    G "a19" ::= 1 ;;
                                    G "a11" ::= 1 ;;
                                    G "a25" ::= 1 ;;
                                    G "calculate_output.return" ::= -1 ;;
                                    RET) (
                                    IF (G "a21" ==? 1 &&? (G "a28" ==? 10 &&? (V "input" ==? 1 &&? G "a25" ==? 1)) &&? G "a11" !=? 1 &&? G "a17" ==? 8 &&? G "a19" !=? 1) (
                                      G "a25" ::= 0 ;;
                                      G "a19" ::= 1 ;;
                                      G "calculate_output.return" ::= 26 ;;
                                      RET) (
                                      IF (G "a11" !=? 1 &&? (G "a19" !=? 1 &&? (G "a17" ==? 8 &&? (V "input" ==? 6 &&? (G "a25" ==? 1 &&? G "a28" ==? 7 ||? G "a28" ==? 7 &&? G "a25" !=? 1 ||? G "a28" ==? 8 &&? G "a25" ==? 1)) &&? G "a21" ==? 1))) (
                                        G "a17" ::= 7 ;;
                                        G "a25" ::= 1 ;;
                                        G "a11" ::= 1 ;;
                                        G "a28" ::= 7 ;;
                                        G "a19" ::= 1 ;;
                                        G "calculate_output.return" ::= -1 ;;
                                        RET) (
                                        IF (G "a17" ==? 8 &&? (G "a19" !=? 1 &&? (V "input" ==? 6 &&? G "a21" ==? 1 &&? G "a25" !=? 1)) &&? G "a11" !=? 1 &&? G "a28" ==? 9) (
                                          G "a28" ::= 10 ;;
                                          G "a19" ::= 1 ;;
                                          G "calculate_output.return" ::= 22 ;;
                                          RET) (
                                          IF (G "a11" !=? 1 &&? (G "a25" !=? 1 &&? (G "a21" ==? 1 &&? (V "input" ==? 1 &&? G "a19" ==? 1) &&? G "a17" ==? 8) &&? G "a28" ==? 11)) (
                                            G "a28" ::= 7 ;;
                                            G "a19" ::= 0 ;;
                                            G "a11" ::= 1 ;;
                                            G "calculate_output.return" ::= -1 ;;
                                            RET) (
                                            IF (G "a11" ==? 1 &&? (G "a19" ==? 1 &&? (G "a21" ==? 1 &&? ((G "a25" ==? 1 ||? G "a25" !=? 1) &&? V "input" ==? 4)) &&? G "a17" ==? 9) &&? G "a28" ==? 9) (
                                              G "a25" ::= 0 ;;
                                              G "a17" ::= 8 ;;
                                              G "calculate_output.return" ::= -1 ;;
                                              RET) (
                                              IF (G "a11" !=? 1 &&? (G "a28" ==? 9 &&? (G "a19" !=? 1 &&? V "input" ==? 5 &&? G "a25" !=? 1 &&? G "a21" ==? 1)) &&? G "a17" ==? 8) (
                                                G "a17" ::= 7 ;;
                                                G "a11" ::= 1 ;;
                                                G "a25" ::= 1 ;;
                                                G "calculate_output.return" ::= -1 ;;
                                                RET) (
                                                IF (G "a11" !=? 1 &&? (G "a17" ==? 8 &&? ((G "a28" ==? 7 &&? G "a25" ==? 1 ||? G "a25" !=? 1 &&? G "a28" ==? 7 ||? G "a28" ==? 8 &&? G "a25" ==? 1) &&? V "input" ==? 3) &&? G "a19" !=? 1) &&? G "a21" ==? 1) (
                                                  G "a11" ::= 1 ;;
                                                  G "a19" ::= 1 ;;
                                                  G "a28" ::= 10 ;;
                                                  G "a25" ::= 1 ;;
                                                  G "calculate_output.return" ::= -1 ;;
                                                  RET) (
                                                  IF (G "a21" ==? 1 &&? (G "a19" !=? 1 &&? (V "input" ==? 5 &&? (G "a28" ==? 8 &&? G "a25" ==? 1 ||? (G "a25" ==? 1 &&? G "a28" ==? 7 ||? G "a25" !=? 1 &&? G "a28" ==? 7)) &&? G "a11" !=? 1 &&? G "a17" ==? 8))) (
                                                    G "a25" ::= 1 ;;
                                                    G "a19" ::= 1 ;;
                                                    G "a28" ::= 7 ;;
                                                    G "calculate_output.return" ::= -1 ;;
                                                    RET) (
                                                    IF (G "a17" ==? 9 &&? (G "a28" ==? 8 &&? (V "input" ==? 1 &&? G "a19" ==? 1 &&? G "a25" !=? 1) &&? G "a11" ==? 1) &&? G "a21" ==? 1) (
                                                      G "a17" ::= 8 ;;
                                                      G "a19" ::= 0 ;;
                                                      G "a28" ::= 9 ;;
                                                      G "a25" ::= 1 ;;
                                                      G "calculate_output.return" ::= 22 ;;
                                                      RET) (
                                                      IF (G "a21" ==? 1 &&? (G "a19" ==? 1 &&? (G "a28" ==? 7 &&? (G "a17" ==? 8 &&? (G "a25" !=? 1 &&? V "input" ==? 3)))) &&? G "a11" !=? 1) (
                                                        G "a25" ::= 1 ;;
                                                        G "a28" ::= 9 ;;
                                                        G "calculate_output.return" ::= 26 ;;
                                                        RET) (
                                                        IF (G "a28" ==? 11 &&? (G "a17" ==? 8 &&? (V "input" ==? 6 &&? G "a21" ==? 1 &&? G "a19" ==? 1 &&? G "a25" !=? 1) &&? G "a11" !=? 1)) (
                                                          G "a17" ::= 7 ;;
                                                          G "a11" ::= 1 ;;
                                                          G "a28" ::= 7 ;;
                                                          G "a25" ::= 1 ;;
                                                          G "calculate_output.return" ::= -1 ;;
                                                          RET) (
                                                          IF (G "a11" !=? 1 &&? (G "a17" ==? 8 &&? (G "a21" ==? 1 &&? (V "input" ==? 3 &&? G "a28" ==? 8)) &&? G "a19" ==? 1) &&? G "a25" ==? 1) (
                                                            G "a28" ::= 10 ;;
                                                            G "a19" ::= 0 ;;
                                                            G "calculate_output.return" ::= 26 ;;
                                                            RET) (
                                                            IF (G "a21" ==? 1 &&? (G "a19" ==? 1 &&? ((G "a25" ==? 1 &&? G "a28" ==? 7 ||? G "a28" ==? 7 &&? G "a25" !=? 1 ||? G "a25" ==? 1 &&? G "a28" ==? 8) &&? V "input" ==? 4) &&? G "a11" ==? 1) &&? G "a17" ==? 9) (
                                                              G "a17" ::= 8 ;;
                                                              G "a25" ::= 1 ;;
                                                              G "a11" ::= 0 ;;
                                                              G "a28" ::= 8 ;;
                                                              G "calculate_output.return" ::= -1 ;;
                                                              RET) (
                                                              IF (G "a11" !=? 1 &&? (G "a17" ==? 8 &&? (V "input" ==? 4 &&? G "a19" ==? 1 &&? G "a28" ==? 8)) &&? G "a21" ==? 1 &&? G "a25" ==? 1) (
                                                                G "calculate_output.return" ::= 22 ;;
                                                                RET) (
                                                                IF (G "a19" ==? 1 &&? (V "input" ==? 4 &&? G "a21" ==? 1 &&? G "a28" ==? 9 &&? G "a25" !=? 1 &&? G "a11" !=? 1 &&? G "a17" ==? 8)) (
                                                                  G "calculate_output.return" ::= 22 ;;
                                                                  RET) (
                                                                  IF (G "a17" ==? 8 &&? (V "input" ==? 1 &&? G "a21" ==? 1 &&? G "a11" !=? 1 &&? G "a19" ==? 1 &&? G "a25" !=? 1 &&? G "a28" ==? 9)) (
                                                                    G "calculate_output.return" ::= 23 ;;
                                                                    RET) (
                                                                    IF (V "input" ==? 4 &&? (G "a25" ==? 1 ||? G "a25" !=? 1) &&? G "a11" !=? 1 &&? G "a21" ==? 1 &&? G "a17" ==? 8 &&? G "a28" ==? 10 &&? G "a19" ==? 1) (
                                                                      G "a25" ::= 1 ;;
                                                                      G "calculate_output.return" ::= 22 ;;
                                                                      RET) (
                                                                      IF (G "a25" !=? 1 &&? (G "a11" ==? 1 &&? (G "a28" ==? 8 &&? (G "a17" ==? 9 &&? V "input" ==? 4 &&? G "a19" ==? 1))) &&? G "a21" ==? 1) (
                                                                        G "a17" ::= 7 ;;
                                                                        G "a11" ::= 0 ;;
                                                                        G "calculate_output.return" ::= 22 ;;
                                                                        RET) (
                                                                        IF (G "a19" !=? 1 &&? (G "a17" ==? 8 &&? (G "a28" ==? 10 &&? (G "a25" ==? 1 &&? (G "a11" !=? 1 &&? V "input" ==? 5) &&? G "a21" ==? 1)))) (
                                                                          G "a19" ::= 1 ;;
                                                                          G "a28" ::= 11 ;;
                                                                          G "calculate_output.return" ::= 23 ;;
                                                                          RET) (
                                                                          IF (G "a21" ==? 1 &&? (V "input" ==? 1 &&? (G "a25" !=? 1 &&? G "a28" ==? 8 ||? G "a25" ==? 1 &&? G "a28" ==? 9)) &&? G "a17" ==? 8 &&? G "a11" !=? 1 &&? G "a19" ==? 1) (
                                                                            IF (G "a11" ==? 1) (
                                                                              G "a19" ::= 0 ;;
                                                                              G "a25" ::= 0 ;;
                                                                              G "a28" ::= 9) (
                                                                              G "a25" ::= 1 ;;
                                                                              G "a28" ::= 9) ;;
                                                                            G "calculate_output.return" ::= 23 ;;
                                                                            RET) (
                                                                            IF (G "a21" ==? 1 &&? (G "a19" ==? 1 &&? (G "a25" ==? 1 &&? (G "a28" ==? 11 &&? V "input" ==? 6)) &&? G "a11" !=? 1 &&? G "a17" ==? 8)) (
                                                                              G "a28" ::= 10 ;;
                                                                              G "calculate_output.return" ::= -1 ;;
                                                                              RET) (
                                                                              IF (G "a11" !=? 1 &&? (G "a19" ==? 1 &&? (G "a28" ==? 10 &&? ((G "a25" ==? 1 ||? G "a25" !=? 1) &&? V "input" ==? 5 &&? G "a17" ==? 8 &&? G "a21" ==? 1)))) (
                                                                                G "a25" ::= 1 ;;
                                                                                G "calculate_output.return" ::= -1 ;;
                                                                                RET) (
                                                                                IF (G "a17" ==? 9 &&? ((G "a25" ==? 1 ||? G "a25" !=? 1) &&? V "input" ==? 6 &&? G "a11" ==? 1) &&? G "a19" ==? 1 &&? G "a21" ==? 1 &&? G "a28" ==? 9) (
                                                                                  G "a17" ::= 8 ;;
                                                                                  G "a28" ::= 8 ;;
                                                                                  G "a25" ::= 1 ;;
                                                                                  G "calculate_output.return" ::= -1 ;;
                                                                                  RET) (
                                                                                  IF (G "a17" ==? 8 &&? (V "input" ==? 6 &&? G "a25" ==? 1 &&? G "a19" !=? 1 &&? G "a11" !=? 1 &&? G "a28" ==? 10) &&? G "a21" ==? 1) (
                                                                                    G "calculate_output.return" ::= 26 ;;
                                                                                    RET) (
                                                                                    IF (G "a19" !=? 1 &&? (G "a17" ==? 8 &&? (G "a11" !=? 1 &&? (V "input" ==? 1 &&? (G "a28" ==? 10 &&? G "a25" !=? 1 ||? G "a25" ==? 1 &&? G "a28" ==? 11 ||? G "a25" !=? 1 &&? G "a28" ==? 11)))) &&? G "a21" ==? 1) (
                                                                                      G "a28" ::= 7 ;;
                                                                                      G "a25" ::= 1 ;;
                                                                                      G "a19" ::= 1 ;;
                                                                                      G "a17" ::= 7 ;;
                                                                                      G "a11" ::= 1 ;;
                                                                                      G "calculate_output.return" ::= 22 ;;
                                                                                      RET) (
                                                                                      IF (V "input" ==? 1 &&? G "a21" ==? 1 &&? G "a28" ==? 9 &&? G "a19" !=? 1 &&? G "a25" !=? 1 &&? G "a17" ==? 8 &&? G "a11" !=? 1) (
                                                                                        G "calculate_output.return" ::= 23 ;;
                                                                                        RET) (
                                                                                        IF (G "a17" ==? 8 &&? (G "a11" !=? 1 &&? (G "a25" !=? 1 &&? V "input" ==? 4 &&? G "a19" ==? 1) &&? G "a28" ==? 7 &&? G "a21" ==? 1)) (
                                                                                          G "a28" ::= 9 ;;
                                                                                          G "calculate_output.return" ::= 23 ;;
                                                                                          RET) (
                                                                                          IF (G "a11" !=? 1 &&? (G "a17" ==? 8 &&? ((G "a25" !=? 1 &&? G "a28" ==? 11 ||? (G "a25" !=? 1 &&? G "a28" ==? 10 ||? G "a28" ==? 11 &&? G "a25" ==? 1)) &&? V "input" ==? 3 &&? G "a21" ==? 1) &&? G "a19" !=? 1)) (
                                                                                            IF (G "a25" ==? 1) (
                                                                                              G "a19" ::= 1 ;;
                                                                                              G "a28" ::= 7 ;;
                                                                                              G "a25" ::= 1 ;;
                                                                                              G "a11" ::= 1) (
                                                                                              G "a28" ::= 7 ;;
                                                                                              G "a25" ::= 1) ;;
                                                                                            G "calculate_output.return" ::= -1 ;;
                                                                                            RET) (
                                                                                            IF (G "a11" !=? 1 &&? ((G "a25" !=? 1 &&? G "a28" ==? 8 ||? G "a25" ==? 1 &&? G "a28" ==? 9) &&? V "input" ==? 5) &&? G "a21" ==? 1 &&? G "a19" !=? 1 &&? G "a17" ==? 8) (
                                                                                              G "a25" ::= 1 ;;
                                                                                              G "a19" ::= 1 ;;
                                                                                              G "a28" ::= 7 ;;
                                                                                              G "calculate_output.return" ::= -1 ;;
                                                                                              RET) (
                                                                                              IF (G "a17" ==? 9 &&? (V "input" ==? 1 &&? (G "a25" ==? 1 ||? G "a25" !=? 1) &&? G "a11" ==? 1 &&? G "a21" ==? 1 &&? G "a19" ==? 1) &&? G "a28" ==? 9) (
                                                                                                G "a28" ::= 7 ;;
                                                                                                G "a17" ::= 8 ;;
                                                                                                G "a25" ::= 0 ;;
                                                                                                G "a11" ::= 0 ;;
                                                                                                G "calculate_output.return" ::= -1 ;;
                                                                                                RET) (
                                                                                                IF (G "a11" !=? 1 &&? (G "a19" ==? 1 &&? (G "a28" ==? 9 &&? V "input" ==? 6 &&? G "a21" ==? 1 &&? G "a17" ==? 8 &&? G "a25" !=? 1))) (
                                                                                                  G "calculate_output.return" ::= 23 ;;
                                                                                                  RET) (
                                                                                                  IF (G "a17" ==? 9 &&? (G "a21" ==? 1 &&? (G "a11" ==? 1 &&? (V "input" ==? 3 &&? (G "a25" ==? 1 &&? G "a28" ==? 8 ||? (G "a28" ==? 7 &&? G "a25" ==? 1 ||? G "a25" !=? 1 &&? G "a28" ==? 7)) &&? G "a19" ==? 1)))) (
                                                                                                    IF (G "a19" ==? 1) (
                                                                                                      G "a25" ::= 0 ;;
                                                                                                      G "a19" ::= 0 ;;
                                                                                                      G "a17" ::= 7 ;;
                                                                                                      G "a28" ::= 9 ;;
                                                                                                      G "a11" ::= 0) (
                                                                                                      G "a19" ::= 0 ;;
                                                                                                      G "a11" ::= 0 ;;
                                                                                                      G "a28" ::= 10 ;;
                                                                                                      G "a25" ::= 1 ;;
                                                                                                      G "a17" ::= 7) ;;
                                                                                                    G "calculate_output.return" ::= 23 ;;
                                                                                                    RET) (
                                                                                                    IF (G "a28" ==? 7 &&? (G "a17" ==? 8 &&? (G "a25" !=? 1 &&? (G "a21" ==? 1 &&? (G "a19" ==? 1 &&? (V "input" ==? 5 &&? G "a11" !=? 1)))))) (
                                                                                                      G "a25" ::= 1 ;;
                                                                                                      G "a28" ::= 8 ;;
                                                                                                      G "calculate_output.return" ::= 21 ;;
                                                                                                      RET) (
                                                                                                      IF (G "a28" ==? 8 &&? (G "a21" ==? 1 &&? (G "a11" !=? 1 &&? (V "input" ==? 1 &&? G "a17" ==? 8 &&? G "a19" ==? 1) &&? G "a25" ==? 1))) (
                                                                                                        G "a28" ::= 10 ;;
                                                                                                        G "calculate_output.return" ::= 26 ;;
                                                                                                        RET) (
                                                                                                        IF (G "a17" ==? 8 &&? (V "input" ==? 6 &&? (G "a25" ==? 1 ||? G "a25" !=? 1) &&? G "a21" ==? 1) &&? G "a28" ==? 10 &&? G "a11" !=? 1 &&? G "a19" ==? 1) (
                                                                                                          G "a25" ::= 0 ;;
                                                                                                          G "calculate_output.return" ::= 22 ;;
                                                                                                          RET) (
                                                                                                          IF (G "a11" !=? 1 &&? (G "a19" !=? 1 &&? ((G "a25" !=? 1 &&? G "a28" ==? 11 ||? (G "a28" ==? 10 &&? G "a25" !=? 1 ||? G "a25" ==? 1 &&? G "a28" ==? 11)) &&? V "input" ==? 5) &&? G "a17" ==? 8) &&? G "a21" ==? 1) (
                                                                                                            G "a25" ::= 0 ;;
                                                                                                            G "a19" ::= 1 ;;
                                                                                                            G "a28" ::= 9 ;;
                                                                                                            G "calculate_output.return" ::= -1 ;;
                                                                                                            RET) (
                                                                                                            IF (G "a17" ==? 8 &&? (G "a21" ==? 1 &&? (G "a11" !=? 1 &&? (G "a25" ==? 1 &&? (G "a28" ==? 8 &&? V "input" ==? 6))) &&? G "a19" ==? 1)) (
                                                                                                              G "calculate_output.return" ::= 26 ;;
                                                                                                              RET) (
                                                                                                              IF (G "a19" ==? 1 &&? (G "a17" ==? 8 &&? (G "a25" !=? 1 &&? V "input" ==? 5 &&? G "a21" ==? 1 &&? G "a11" !=? 1)) &&? G "a28" ==? 11) (
                                                                                                                G "a28" ::= 7 ;;
                                                                                                                G "a25" ::= 1 ;;
                                                                                                                G "calculate_output.return" ::= -1 ;;
                                                                                                                RET) (
                                                                                                                IF (G "a11" ==? 1 &&? (G "a17" ==? 9 &&? (G "a28" ==? 9 &&? (G "a19" ==? 1 &&? ((G "a25" ==? 1 ||? G "a25" !=? 1) &&? V "input" ==? 5))) &&? G "a21" ==? 1)) (
                                                                                                                  IF (G "a11" ==? 1) (
                                                                                                                    G "a25" ::= 0 ;;
                                                                                                                    G "a17" ::= 8) (
                                                                                                                    G "a28" ::= 7 ;;
                                                                                                                    G "a25" ::= 0 ;;
                                                                                                                    G "a11" ::= 0 ;;
                                                                                                                    G "a19" ::= 0 ;;
                                                                                                                    G "a17" ::= 8) ;;
                                                                                                                  G "calculate_output.return" ::= 25 ;;
                                                                                                                  RET) (
                                                                                                                  IF (V "input" ==? 3 &&? G "a19" ==? 1 &&? G "a21" ==? 1 &&? G "a17" ==? 8 &&? G "a25" !=? 1 &&? G "a28" ==? 11 &&? G "a11" !=? 1) (
                                                                                                                    G "a25" ::= 1 ;;
                                                                                                                    G "a11" ::= 1 ;;
                                                                                                                    G "a28" ::= 10 ;;
                                                                                                                    G "calculate_output.return" ::= -1 ;;
                                                                                                                    RET) (
                                                                                                                    IF (G "a19" ==? 1 &&? (G "a21" ==? 1 &&? (V "input" ==? 5 &&? (G "a25" ==? 1 &&? G "a28" ==? 8 ||? (G "a28" ==? 7 &&? G "a25" ==? 1 ||? G "a25" !=? 1 &&? G "a28" ==? 7)) &&? G "a11" ==? 1 &&? G "a17" ==? 9))) (
                                                                                                                      IF (G "a25" ==? 1) (
                                                                                                                        G "a11" ::= 0 ;;
                                                                                                                        G "a19" ::= 0 ;;
                                                                                                                        G "a25" ::= 1 ;;
                                                                                                                        G "a28" ::= 10 ;;
                                                                                                                        G "a17" ::= 8) (
                                                                                                                        G "a17" ::= 8 ;;
                                                                                                                        G "a25" ::= 1 ;;
                                                                                                                        G "a11" ::= 0 ;;
                                                                                                                        G "a28" ::= 8) ;;
                                                                                                                      G "calculate_output.return" ::= 22 ;;
                                                                                                                      RET) (
                                                                                                                      IF (G "a19" ==? 1 &&? (G "a11" !=? 1 &&? ((G "a25" ==? 1 ||? G "a25" !=? 1) &&? V "input" ==? 3) &&? G "a28" ==? 10 &&? G "a21" ==? 1) &&? G "a17" ==? 8) (
                                                                                                                        G "a25" ::= 0 ;;
                                                                                                                        G "calculate_output.return" ::= -1 ;;
                                                                                                                        RET) (
                                                                                                                        IF (G "a11" !=? 1 &&? (V "input" ==? 4 &&? G "a17" ==? 8 &&? G "a25" !=? 1 &&? G "a21" ==? 1 &&? G "a28" ==? 11) &&? G "a19" ==? 1) (
                                                                                                                          WHEN (G "a11" ==? 1) (
                                                                                                                            G "a28" ::= 8 ;;
                                                                                                                            G "a19" ::= 0) ;;
                                                                                                                          G "calculate_output.return" ::= 22 ;;
                                                                                                                          RET) (
                                                                                                                          IF (G "a19" !=? 1 &&? (V "input" ==? 4 &&? (G "a25" !=? 1 &&? G "a28" ==? 10 ||? G "a28" ==? 11 &&? G "a25" ==? 1 ||? G "a25" !=? 1 &&? G "a28" ==? 11) &&? G "a21" ==? 1) &&? G "a17" ==? 8 &&? G "a11" !=? 1) (
                                                                                                                            IF (G "a17" ==? 7) (
                                                                                                                              G "a25" ::= 0 ;;
                                                                                                                              G "a28" ::= 9) (
                                                                                                                              G "a11" ::= 1 ;;
                                                                                                                              G "a17" ::= 7 ;;
                                                                                                                              G "a28" ::= 10 ;;
                                                                                                                              G "a25" ::= 0 ;;
                                                                                                                              G "a19" ::= 1) ;;
                                                                                                                            G "calculate_output.return" ::= -1 ;;
                                                                                                                            RET) (
                                                                                                                            IF (G "a11" !=? 1 &&? (G "a17" ==? 8 &&? (G "a25" ==? 1 &&? V "input" ==? 4 &&? G "a19" ==? 1 &&? G "a28" ==? 11) &&? G "a21" ==? 1)) (
                                                                                                                              G "a28" ::= 9 ;;
                                                                                                                              G "a11" ::= 1 ;;
                                                                                                                              G "a25" ::= 0 ;;
                                                                                                                              G "calculate_output.return" ::= -1 ;;
                                                                                                                              RET) (
                                                                                                                              IF (G "a21" ==? 1 &&? ((G "a28" ==? 8 &&? G "a25" !=? 1 ||? G "a28" ==? 9 &&? G "a25" ==? 1) &&? V "input" ==? 6) &&? G "a11" !=? 1 &&? G "a19" !=? 1 &&? G "a17" ==? 8) (
                                                                                                                                G "a19" ::= 1 ;;
                                                                                                                                G "a11" ::= 1 ;;
                                                                                                                                G "a17" ::= 7 ;;
                                                                                                                                G "a28" ::= 7 ;;
                                                                                                                                G "a25" ::= 1 ;;
                                                                                                                                G "calculate_output.return" ::= -1 ;;
                                                                                                                                RET) (
                                                                                                                                IF (G "a19" ==? 1 &&? (G "a21" ==? 1 &&? (G "a25" !=? 1 &&? V "input" ==? 3 &&? G "a17" ==? 9) &&? G "a28" ==? 8 &&? G "a11" ==? 1)) (
                                                                                                                                  G "a25" ::= 1 ;;
                                                                                                                                  G "a11" ::= 0 ;;
                                                                                                                                  G "a17" ::= 8 ;;
                                                                                                                                  G "a28" ::= 7 ;;
                                                                                                                                  G "a19" ::= 0 ;;
                                                                                                                                  G "calculate_output.return" ::= -1 ;;
                                                                                                                                  RET) (
                                                                                                                                  IF (G "a17" ==? 8 &&? (G "a21" ==? 1 &&? (V "input" ==? 5 &&? (G "a25" !=? 1 &&? G "a28" ==? 8 ||? G "a28" ==? 9 &&? G "a25" ==? 1) &&? G "a19" ==? 1) &&? G "a11" !=? 1)) (
                                                                                                                                    G "a11" ::= 1 ;;
                                                                                                                                    G "a19" ::= 0 ;;
                                                                                                                                    G "a25" ::= 1 ;;
                                                                                                                                    G "a17" ::= 7 ;;
                                                                                                                                    G "a28" ::= 9 ;;
                                                                                                                                    G "calculate_output.return" ::= -1 ;;
                                                                                                                                    RET) (
                                                                                                                                    IF (G "a19" ==? 1 &&? (G "a17" ==? 8 &&? (V "input" ==? 5 &&? G "a11" !=? 1) &&? G "a21" ==? 1 &&? G "a25" ==? 1 &&? G "a28" ==? 8)) (
                                                                                                                                      G "a28" ::= 11 ;;
                                                                                                                                      G "calculate_output.return" ::= 23 ;;
                                                                                                                                      RET) (
                                                                                                                                      IF (G "a11" !=? 1 &&? (G "a21" ==? 1 &&? V "input" ==? 4 &&? G "a28" ==? 10 &&? G "a17" ==? 8) &&? G "a19" !=? 1 &&? G "a25" ==? 1) (
                                                                                                                                        G "calculate_output.return" ::= 22 ;;
                                                                                                                                        RET) (
                                                                                                                                        IF (G "a28" ==? 8 &&? (G "a19" ==? 1 &&? (G "a11" ==? 1 &&? (G "a25" !=? 1 &&? (G "a17" ==? 9 &&? V "input" ==? 6))) &&? G "a21" ==? 1)) (
                                                                                                                                          IF (G "a25" ==? 1) (
                                                                                                                                            G "a17" ::= 8 ;;
                                                                                                                                            G "a11" ::= 0) (
                                                                                                                                            G "a28" ::= 11 ;;
                                                                                                                                            G "a17" ::= 7) ;;
                                                                                                                                          G "calculate_output.return" ::= 21 ;;
                                                                                                                                          RET) (
                                                                                                                                          IF (G "a11" !=? 1 &&? (G "a21" ==? 1 &&? (V "input" ==? 6 &&? (G "a28" ==? 10 &&? G "a25" !=? 1 ||? G "a25" ==? 1 &&? G "a28" ==? 11 ||? G "a25" !=? 1 &&? G "a28" ==? 11)) &&? G "a17" ==? 8 &&? G "a19" !=? 1)) (
                                                                                                                                            G "a28" ::= 11 ;;
                                                                                                                                            G "a19" ::= 1 ;;
                                                                                                                                            G "a25" ::= 1 ;;
                                                                                                                                            G "calculate_output.return" ::= 22 ;;
                                                                                                                                            RET) (
                                                                                                                                            IF (G "a25" !=? 1 &&? (G "a19" ==? 1 &&? V "input" ==? 3) &&? G "a28" ==? 9 &&? G "a21" ==? 1 &&? G "a17" ==? 8 &&? G "a11" !=? 1) (
                                                                                                                                              G "a19" ::= 0 ;;
                                                                                                                                              G "a28" ::= 7 ;;
                                                                                                                                              G "calculate_output.return" ::= 25 ;;
                                                                                                                                              RET) (
                                                                                                                                              IF (G "a17" ==? 8 &&? (V "input" ==? 4 &&? (G "a28" ==? 8 &&? G "a25" !=? 1 ||? G "a25" ==? 1 &&? G "a28" ==? 9) &&? G "a21" ==? 1 &&? G "a19" !=? 1) &&? G "a11" !=? 1) (
                                                                                                                                                G "a28" ::= 8 ;;
                                                                                                                                                G "a25" ::= 0 ;;
                                                                                                                                                G "calculate_output.return" ::= 22 ;;
                                                                                                                                                RET) (
                                                                                                                                                IF (G "a11" !=? 1 &&? (G "a19" ==? 1 &&? V "input" ==? 5 &&? G "a17" ==? 8 &&? G "a21" ==? 1) &&? G "a28" ==? 9 &&? G "a25" !=? 1) (
                                                                                                                                                  G "calculate_output.return" ::= 21 ;;
                                                                                                                                                  RET) (
                                                                                                                                                  IF (G "a11" ==? 1 &&? (G "a19" ==? 1 &&? (G "a21" ==? 1 &&? (G "a17" ==? 9 &&? V "input" ==? 5 &&? G "a25" !=? 1))) &&? G "a28" ==? 8) (
                                                                                                                                                    G "a17" ::= 7 ;;
                                                                                                                                                    G "calculate_output.return" ::= -1 ;;
                                                                                                                                                    RET) (
                                                                                                                                                    IF (G "a11" !=? 1 &&? (G "a21" ==? 1 &&? (G "a19" ==? 1 &&? (G "a17" ==? 8 &&? (G "a25" ==? 1 &&? V "input" ==? 5)) &&? G "a28" ==? 11))) (
                                                                                                                                                      G "calculate_output.return" ::= -1 ;;
                                                                                                                                                      RET) (
                                                                                                                                                      WHEN (G "a19" ==? 1 &&? (G "a17" ==? 8 &&? ((G "a25" !=? 1 &&? G "a28" ==? 8 ||? G "a25" ==? 1 &&? G "a28" ==? 9) &&? V "input" ==? 3 &&? G "a11" !=? 1 &&? G "a21" ==? 1))) (
                                                                                                                                                        G "a25" ::= 0 ;;
                                                                                                                                                        G "a28" ::= 10 ;;
                                                                                                                                                        G "calculate_output.return" ::= 22 ;;
                                                                                                                                                        RET))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) ;;
  WHEN (G "a25" !=? 1 &&? G "a11" ==? 1 &&? G "a28" ==? 7 &&? G "a19" !=? 1 &&? G "a21" ==? 1 &&? G "a17" ==? 8) (
    "svcomp.discard.0" ::= 0 ;;
    STOP) ;;
  WHEN (G "a25" ==? 1 &&? G "a11" ==? 1 &&? G "a28" ==? 10 &&? G "a19" ==? 1 &&? G "a21" ==? 1 &&? G "a17" ==? 8) (
    "svcomp.discard.1" ::= 0 ;;
    STOP) ;;
  WHEN (G "a25" ==? 1 &&? G "a11" !=? 1 &&? G "a28" ==? 7 &&? G "a19" ==? 1 &&? G "a21" ==? 1 &&? G "a17" ==? 8) (
    "svcomp.discard.2" ::= 0 ;;
    STOP) ;;
  WHEN (G "a25" ==? 1 &&? G "a11" ==? 1 &&? G "a28" ==? 7 &&? G "a19" ==? 1 &&? G "a21" ==? 1 &&? G "a17" ==? 7) (
    "svcomp.discard.3" ::= 0 ;;
    STOP) ;;
  WHEN (G "a25" ==? 1 &&? G "a11" ==? 1 &&? G "a28" ==? 9 &&? G "a19" ==? 1 &&? G "a21" ==? 1 &&? G "a17" ==? 8) (
    "svcomp.discard.4" ::= 0 ;;
    STOP) ;;
  WHEN (G "a25" ==? 1 &&? G "a11" ==? 1 &&? G "a28" ==? 9 &&? G "a19" !=? 1 &&? G "a21" ==? 1 &&? G "a17" ==? 7) (
    "svcomp.discard.5" ::= 0 ;;
    STOP) ;;
  WHEN (G "a25" !=? 1 &&? G "a11" ==? 1 &&? G "a28" ==? 10 &&? G "a19" !=? 1 &&? G "a21" ==? 1 &&? G "a17" ==? 7) (
    "svcomp.discard.6" ::= 0 ;;
    STOP) ;;
  WHEN (G "a25" !=? 1 &&? G "a11" ==? 1 &&? G "a28" ==? 9 &&? G "a19" ==? 1 &&? G "a21" ==? 1 &&? G "a17" ==? 8) (
    "svcomp.discard.7" ::= 0 ;;
    STOP) ;;
  WHEN (G "a25" !=? 1 &&? G "a11" ==? 1 &&? G "a28" ==? 7 &&? G "a19" ==? 1 &&? G "a21" ==? 1 &&? G "a17" ==? 8) (
    "svcomp.discard.8" ::= 0 ;;
    STOP) ;;
  WHEN (G "a25" ==? 1 &&? G "a11" ==? 1 &&? G "a28" ==? 8 &&? G "a19" ==? 1 &&? G "a21" ==? 1 &&? G "a17" ==? 8) (
    "svcomp.discard.9" ::= 0 ;;
    STOP) ;;
  WHEN (G "a25" ==? 1 &&? G "a11" ==? 1 &&? G "a28" ==? 11 &&? G "a19" !=? 1 &&? G "a21" ==? 1 &&? G "a17" ==? 8) (
    "svcomp.discard.10" ::= 0 ;;
    STOP) ;;
  WHEN (G "a25" ==? 1 &&? G "a11" !=? 1 &&? G "a28" ==? 7 &&? G "a19" ==? 1 &&? G "a21" ==? 1 &&? G "a17" ==? 7) (
    "svcomp.discard.11" ::= 0 ;;
    STOP) ;;
  WHEN (G "a25" !=? 1 &&? G "a11" ==? 1 &&? G "a28" ==? 8 &&? G "a19" ==? 1 &&? G "a21" ==? 1 &&? G "a17" ==? 7) (
    "svcomp.discard.12" ::= 0 ;;
    STOP) ;;
  WHEN (G "a25" ==? 1 &&? G "a11" !=? 1 &&? G "a28" ==? 10 &&? G "a19" !=? 1 &&? G "a21" ==? 1 &&? G "a17" ==? 7) (
    "svcomp.discard.13" ::= 0 ;;
    STOP) ;;
  WHEN (G "a25" ==? 1 &&? G "a11" !=? 1 &&? G "a28" ==? 11 &&? G "a19" ==? 1 &&? G "a21" ==? 1 &&? G "a17" ==? 7) (
    "svcomp.discard.14" ::= 0 ;;
    STOP) ;;
  WHEN (G "a25" ==? 1 &&? G "a11" !=? 1 &&? G "a28" ==? 8 &&? G "a19" ==? 1 &&? G "a21" ==? 1 &&? G "a17" ==? 7) (
    "svcomp.discard.15" ::= 0 ;;
    STOP) ;;
  WHEN (G "a25" !=? 1 &&? G "a11" !=? 1 &&? G "a28" ==? 8 &&? G "a19" ==? 1 &&? G "a21" ==? 1 &&? G "a17" ==? 7) (
    "svcomp.discard.16" ::= 0 ;;
    STOP) ;;
  WHEN (G "a25" !=? 1 &&? G "a11" !=? 1 &&? G "a28" ==? 9 &&? G "a19" !=? 1 &&? G "a21" ==? 1 &&? G "a17" ==? 7) (
    "svcomp.discard.17" ::= 0 ;;
    STOP) ;;
  WHEN (G "a25" !=? 1 &&? G "a11" !=? 1 &&? G "a28" ==? 7 &&? G "a19" ==? 1 &&? G "a21" ==? 1 &&? G "a17" ==? 7) (
    "svcomp.discard.18" ::= 0 ;;
    STOP) ;;
  WHEN (G "a25" !=? 1 &&? G "a11" ==? 1 &&? G "a28" ==? 8 &&? G "a19" ==? 1 &&? G "a21" ==? 1 &&? G "a17" ==? 8) (
    "svcomp.discard.19" ::= 0 ;;
    STOP) ;;
  WHEN (G "a25" !=? 1 &&? G "a11" ==? 1 &&? G "a28" ==? 9 &&? G "a19" !=? 1 &&? G "a21" ==? 1 &&? G "a17" ==? 8) (
    "svcomp.discard.20" ::= 0 ;;
    STOP) ;;
  WHEN (G "a25" ==? 1 &&? G "a11" !=? 1 &&? G "a28" ==? 7 &&? G "a19" !=? 1 &&? G "a21" ==? 1 &&? G "a17" ==? 7) (
    "svcomp.discard.21" ::= 0 ;;
    STOP) ;;
  WHEN (G "a25" !=? 1 &&? G "a11" ==? 1 &&? G "a28" ==? 11 &&? G "a19" !=? 1 &&? G "a21" ==? 1 &&? G "a17" ==? 8) (
    "svcomp.discard.22" ::= 0 ;;
    STOP) ;;
  WHEN (G "a25" !=? 1 &&? G "a11" ==? 1 &&? G "a28" ==? 8 &&? G "a19" !=? 1 &&? G "a21" ==? 1 &&? G "a17" ==? 8) (
    "svcomp.discard.23" ::= 0 ;;
    STOP) ;;
  WHEN (G "a25" ==? 1 &&? G "a11" ==? 1 &&? G "a28" ==? 10 &&? G "a19" !=? 1 &&? G "a21" ==? 1 &&? G "a17" ==? 8) (
    "svcomp.discard.24" ::= 0 ;;
    STOP) ;;
  WHEN (G "a25" !=? 1 &&? G "a11" ==? 1 &&? G "a28" ==? 9 &&? G "a19" ==? 1 &&? G "a21" ==? 1 &&? G "a17" ==? 7) (
    "svcomp.discard.25" ::= 0 ;;
    STOP) ;;
  WHEN (G "a25" ==? 1 &&? G "a11" ==? 1 &&? G "a28" ==? 11 &&? G "a19" ==? 1 &&? G "a21" ==? 1 &&? G "a17" ==? 8) (
    "svcomp.discard.26" ::= 0 ;;
    STOP) ;;
  WHEN (G "a25" ==? 1 &&? G "a11" ==? 1 &&? G "a28" ==? 8 &&? G "a19" !=? 1 &&? G "a21" ==? 1 &&? G "a17" ==? 7) (
    "svcomp.discard.27" ::= 0 ;;
    STOP) ;;
  WHEN (G "a25" !=? 1 &&? G "a11" !=? 1 &&? G "a28" ==? 8 &&? G "a19" !=? 1 &&? G "a21" ==? 1 &&? G "a17" ==? 7) (
    "svcomp.discard.28" ::= 0 ;;
    STOP) ;;
  WHEN (G "a25" ==? 1 &&? G "a11" ==? 1 &&? G "a28" ==? 8 &&? G "a19" !=? 1 &&? G "a21" ==? 1 &&? G "a17" ==? 8) (
    "svcomp.discard.29" ::= 0 ;;
    STOP) ;;
  WHEN (G "a25" ==? 1 &&? G "a11" ==? 1 &&? G "a28" ==? 7 &&? G "a19" ==? 1 &&? G "a21" ==? 1 &&? G "a17" ==? 8) (
    "svcomp.discard.30" ::= 0 ;;
    STOP) ;;
  WHEN (G "a25" !=? 1 &&? G "a11" ==? 1 &&? G "a28" ==? 10 &&? G "a19" ==? 1 &&? G "a21" ==? 1 &&? G "a17" ==? 8) (
    "svcomp.discard.31" ::= 0 ;;
    STOP) ;;
  WHEN (G "a25" ==? 1 &&? G "a11" ==? 1 &&? G "a28" ==? 8 &&? G "a19" ==? 1 &&? G "a21" ==? 1 &&? G "a17" ==? 7) (
    "svcomp.discard.32" ::= 0 ;;
    STOP) ;;
  WHEN (G "a25" !=? 1 &&? G "a11" !=? 1 &&? G "a28" ==? 9 &&? G "a19" ==? 1 &&? G "a21" ==? 1 &&? G "a17" ==? 7) (
    "svcomp.discard.33" ::= 0 ;;
    STOP) ;;
  WHEN (G "a25" !=? 1 &&? G "a11" ==? 1 &&? G "a28" ==? 7 &&? G "a19" ==? 1 &&? G "a21" ==? 1 &&? G "a17" ==? 7) (
    "svcomp.discard.34" ::= 0 ;;
    STOP) ;;
  WHEN (G "a25" ==? 1 &&? G "a11" !=? 1 &&? G "a28" ==? 8 &&? G "a19" !=? 1 &&? G "a21" ==? 1 &&? G "a17" ==? 7) (
    "svcomp.discard.35" ::= 0 ;;
    STOP) ;;
  WHEN (G "a25" !=? 1 &&? G "a11" ==? 1 &&? G "a28" ==? 9 &&? G "a19" !=? 1 &&? G "a21" ==? 1 &&? G "a17" ==? 7) (
    "svcomp.discard.36" ::= 0 ;;
    STOP) ;;
  WHEN (G "a25" !=? 1 &&? G "a11" ==? 1 &&? G "a28" ==? 8 &&? G "a19" !=? 1 &&? G "a21" ==? 1 &&? G "a17" ==? 7) (
    "svcomp.discard.37" ::= 0 ;;
    STOP) ;;
  WHEN (G "a25" ==? 1 &&? G "a11" ==? 1 &&? G "a28" ==? 11 &&? G "a19" !=? 1 &&? G "a21" ==? 1 &&? G "a17" ==? 7) (
    "svcomp.discard.38" ::= 0 ;;
    STOP) ;;
  WHEN (G "a25" ==? 1 &&? G "a11" !=? 1 &&? G "a28" ==? 11 &&? G "a19" !=? 1 &&? G "a21" ==? 1 &&? G "a17" ==? 7) (
    "svcomp.discard.39" ::= 0 ;;
    STOP) ;;
  WHEN (G "a25" ==? 1 &&? G "a11" ==? 1 &&? G "a28" ==? 7 &&? G "a19" !=? 1 &&? G "a21" ==? 1 &&? G "a17" ==? 7) (
    "svcomp.discard.40" ::= 0 ;;
    STOP) ;;
  WHEN (G "a25" !=? 1 &&? G "a11" ==? 1 &&? G "a28" ==? 11 &&? G "a19" ==? 1 &&? G "a21" ==? 1 &&? G "a17" ==? 7) (
    "svcomp.discard.41" ::= 0 ;;
    STOP) ;;
  WHEN (G "a25" !=? 1 &&? G "a11" ==? 1 &&? G "a28" ==? 10 &&? G "a19" !=? 1 &&? G "a21" ==? 1 &&? G "a17" ==? 8) (
    "svcomp.discard.42" ::= 0 ;;
    STOP) ;;
  WHEN (G "a25" !=? 1 &&? G "a11" !=? 1 &&? G "a28" ==? 11 &&? G "a19" ==? 1 &&? G "a21" ==? 1 &&? G "a17" ==? 7) (
    "svcomp.discard.43" ::= 0 ;;
    STOP) ;;
  WHEN (G "a25" ==? 1 &&? G "a11" ==? 1 &&? G "a28" ==? 7 &&? G "a19" !=? 1 &&? G "a21" ==? 1 &&? G "a17" ==? 8) (
    "svcomp.discard.44" ::= 0 ;;
    STOP) ;;
  WHEN (G "a25" ==? 1 &&? G "a11" ==? 1 &&? G "a28" ==? 10 &&? G "a19" ==? 1 &&? G "a21" ==? 1 &&? G "a17" ==? 7) (
    "svcomp.discard.45" ::= 0 ;;
    STOP) ;;
  WHEN (G "a25" !=? 1 &&? G "a11" ==? 1 &&? G "a28" ==? 11 &&? G "a19" !=? 1 &&? G "a21" ==? 1 &&? G "a17" ==? 7) (
    "svcomp.discard.46" ::= 0 ;;
    STOP) ;;
  WHEN (G "a25" !=? 1 &&? G "a11" !=? 1 &&? G "a28" ==? 7 &&? G "a19" !=? 1 &&? G "a21" ==? 1 &&? G "a17" ==? 7) (
    "svcomp.discard.47" ::= 0 ;;
    STOP) ;;
  WHEN (G "a25" ==? 1 &&? G "a11" ==? 1 &&? G "a28" ==? 9 &&? G "a19" ==? 1 &&? G "a21" ==? 1 &&? G "a17" ==? 7) (
    "svcomp.discard.48" ::= 0 ;;
    STOP) ;;
  WHEN (G "a25" ==? 1 &&? G "a11" ==? 1 &&? G "a28" ==? 10 &&? G "a19" !=? 1 &&? G "a21" ==? 1 &&? G "a17" ==? 7) (
    FAIL) ;;
  WHEN (G "a25" !=? 1 &&? G "a11" !=? 1 &&? G "a28" ==? 11 &&? G "a19" !=? 1 &&? G "a21" ==? 1 &&? G "a17" ==? 7) (
    "svcomp.discard.49" ::= 0 ;;
    STOP) ;;
  WHEN (G "a25" !=? 1 &&? G "a11" !=? 1 &&? G "a28" ==? 10 &&? G "a19" !=? 1 &&? G "a21" ==? 1 &&? G "a17" ==? 7) (
    "svcomp.discard.50" ::= 0 ;;
    STOP) ;;
  WHEN (G "a25" ==? 1 &&? G "a11" !=? 1 &&? G "a28" ==? 9 &&? G "a19" ==? 1 &&? G "a21" ==? 1 &&? G "a17" ==? 7) (
    "svcomp.discard.51" ::= 0 ;;
    STOP) ;;
  WHEN (G "a25" ==? 1 &&? G "a11" !=? 1 &&? G "a28" ==? 10 &&? G "a19" ==? 1 &&? G "a21" ==? 1 &&? G "a17" ==? 7) (
    "svcomp.discard.52" ::= 0 ;;
    STOP) ;;
  WHEN (G "a25" !=? 1 &&? G "a11" ==? 1 &&? G "a28" ==? 7 &&? G "a19" !=? 1 &&? G "a21" ==? 1 &&? G "a17" ==? 7) (
    "svcomp.discard.53" ::= 0 ;;
    STOP) ;;
  WHEN (G "a25" !=? 1 &&? G "a11" !=? 1 &&? G "a28" ==? 10 &&? G "a19" ==? 1 &&? G "a21" ==? 1 &&? G "a17" ==? 7) (
    "svcomp.discard.54" ::= 0 ;;
    STOP) ;;
  WHEN (G "a25" !=? 1 &&? G "a11" ==? 1 &&? G "a28" ==? 11 &&? G "a19" ==? 1 &&? G "a21" ==? 1 &&? G "a17" ==? 8) (
    "svcomp.discard.55" ::= 0 ;;
    STOP) ;;
  WHEN (G "a25" ==? 1 &&? G "a11" ==? 1 &&? G "a28" ==? 9 &&? G "a19" !=? 1 &&? G "a21" ==? 1 &&? G "a17" ==? 8) (
    "svcomp.discard.56" ::= 0 ;;
    STOP) ;;
  WHEN (G "a25" ==? 1 &&? G "a11" ==? 1 &&? G "a28" ==? 11 &&? G "a19" ==? 1 &&? G "a21" ==? 1 &&? G "a17" ==? 7) (
    "svcomp.discard.57" ::= 0 ;;
    STOP) ;;
  WHEN (G "a25" !=? 1 &&? G "a11" ==? 1 &&? G "a28" ==? 10 &&? G "a19" ==? 1 &&? G "a21" ==? 1 &&? G "a17" ==? 7) (
    "svcomp.discard.58" ::= 0 ;;
    STOP) ;;
  WHEN (G "a25" ==? 1 &&? G "a11" !=? 1 &&? G "a28" ==? 9 &&? G "a19" !=? 1 &&? G "a21" ==? 1 &&? G "a17" ==? 7) (
    "svcomp.discard.59" ::= 0 ;;
    STOP) ;;
  G "calculate_output.return" ::= -2

def program : Program where
  ints := [("a" : GVar), ("e" : GVar), ("d" : GVar), ("f" : GVar), ("c" : GVar), ("u" : GVar), ("v" : GVar), ("w" : GVar), ("x" : GVar), ("y" : GVar), ("z" : GVar), ("a25" : GVar), ("a11" : GVar), ("a28" : GVar), ("a19" : GVar), ("a21" : GVar), ("a17" : GVar), ("main.return" : GVar), ("calculate_output.return" : GVar)]
  arrays := []
  procs := [
    ("main", proc [] ["output", "input"] mainBody),
    ("calculate_output", proc ["input"] [("svcomp.discard.0" : Var), ("svcomp.discard.1" : Var), ("svcomp.discard.2" : Var), ("svcomp.discard.3" : Var), ("svcomp.discard.4" : Var), ("svcomp.discard.5" : Var), ("svcomp.discard.6" : Var), ("svcomp.discard.7" : Var), ("svcomp.discard.8" : Var), ("svcomp.discard.9" : Var), ("svcomp.discard.10" : Var), ("svcomp.discard.11" : Var), ("svcomp.discard.12" : Var), ("svcomp.discard.13" : Var), ("svcomp.discard.14" : Var), ("svcomp.discard.15" : Var), ("svcomp.discard.16" : Var), ("svcomp.discard.17" : Var), ("svcomp.discard.18" : Var), ("svcomp.discard.19" : Var), ("svcomp.discard.20" : Var), ("svcomp.discard.21" : Var), ("svcomp.discard.22" : Var), ("svcomp.discard.23" : Var), ("svcomp.discard.24" : Var), ("svcomp.discard.25" : Var), ("svcomp.discard.26" : Var), ("svcomp.discard.27" : Var), ("svcomp.discard.28" : Var), ("svcomp.discard.29" : Var), ("svcomp.discard.30" : Var), ("svcomp.discard.31" : Var), ("svcomp.discard.32" : Var), ("svcomp.discard.33" : Var), ("svcomp.discard.34" : Var), ("svcomp.discard.35" : Var), ("svcomp.discard.36" : Var), ("svcomp.discard.37" : Var), ("svcomp.discard.38" : Var), ("svcomp.discard.39" : Var), ("svcomp.discard.40" : Var), ("svcomp.discard.41" : Var), ("svcomp.discard.42" : Var), ("svcomp.discard.43" : Var), ("svcomp.discard.44" : Var), ("svcomp.discard.45" : Var), ("svcomp.discard.46" : Var), ("svcomp.discard.47" : Var), ("svcomp.discard.48" : Var), ("svcomp.discard.49" : Var), ("svcomp.discard.50" : Var), ("svcomp.discard.51" : Var), ("svcomp.discard.52" : Var), ("svcomp.discard.53" : Var), ("svcomp.discard.54" : Var), ("svcomp.discard.55" : Var), ("svcomp.discard.56" : Var), ("svcomp.discard.57" : Var), ("svcomp.discard.58" : Var), ("svcomp.discard.59" : Var)] calculate_outputBody)]
  main := "main"

/-! ## Specification -/

/-- Assertion safety: no precondition and no postcondition, so
`Holds spec program` says that no execution of `main` faults (a failed
`assert`, a division by zero, an out-of-bounds access, ...). -/
def spec : Spec where
  pre := fun _ => True
  post := fun _ _ => True

end LHL.Bench.Svd.EcaProblem02Label15
