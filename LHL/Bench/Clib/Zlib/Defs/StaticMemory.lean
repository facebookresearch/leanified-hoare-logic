-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code

/-
Read-only tables stored at fixed logical addresses in `mem`.

Cell zero
remains the null pointer. The lists below are used only to construct an initial
memory image for programs and tests; translated code reads them through
ordinary `mem` loads.
-/

namespace LHL.Bench.Clib.Zlib.StaticMemory

def lbase : List Int :=
  [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31,
   35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258, 0, 0]

def lext : List Int :=
  [16, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 18, 18, 18, 18,
   19, 19, 19, 19, 20, 20, 20, 20, 21, 21, 21, 21, 16, 203, 77]

def dbase : List Int :=
  [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193,
   257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145,
   8193, 12289, 16385, 24577, 0, 0]

def dext : List Int :=
  [16, 16, 16, 16, 17, 17, 18, 18, 19, 19, 20, 20, 21, 21, 22, 22,
   23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 64, 64]

def order : List Int :=
  [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15]

/- The four scalar columns of `configuration_table` from deflate.c. Function
pointers are represented by the explicit dispatch in the deflate driver. -/
def configGood : List Int := [0, 4, 4, 4, 4, 8, 8, 8, 32, 32]
def configLazy : List Int := [0, 4, 5, 6, 4, 16, 16, 32, 128, 258]
def configNice : List Int := [0, 8, 16, 32, 16, 32, 128, 128, 258, 258]
def configChain : List Int := [0, 4, 8, 32, 16, 32, 128, 256, 1024, 4096]

def lbaseAddr : Int := 1
def lextAddr : Int := lbaseAddr + lbase.length
def dbaseAddr : Int := lextAddr + lext.length
def dextAddr : Int := dbaseAddr + dbase.length
def orderAddr : Int := dextAddr + dext.length
def configGoodAddr : Int := orderAddr + order.length
def configLazyAddr : Int := configGoodAddr + configGood.length
def configNiceAddr : Int := configLazyAddr + configLazy.length
def configChainAddr : Int := configNiceAddr + configNice.length
def versionAddr : Int := configChainAddr + configChain.length
def version : List Int := [49, 46, 51, 46, 49, 0] -- "1.3.1\0"
def firstFree : Int := versionAddr + version.length

def image : List Int := [0] ++ lbase ++ lext ++ dbase ++ dext ++ order ++
  configGood ++ configLazy ++ configNice ++ configChain ++ version

end LHL.Bench.Clib.Zlib.StaticMemory
