import CAP.UniPos.PolySound
import CAP.Enum.ListSound

/-! Price columns, ordinary (0..69) followed by both refined rows
(70..209). All polynomial coefficients are unscaled integers. -/
noncomputable section
namespace Thomson18.Prices
open CAP.UniPos CAP.Enum

structure Shares where
  zero : ℕ
  one : ℕ
  two : ℕ

structure Witness where
  poly : ℕ
  start : ℕ
  cuts : List ℕ

def empty : Witness := ⟨0,0,[]⟩

structure Column where
  base : ℤ
  loss : ℤ
  free : Shares
  edge : Shares
  prices : ℕ
  proofs : List Witness

def params : PParams := ⟨9,72,72,752,64,2^64,0⟩

def mode (i : ℕ) := i / 70
def link (i : ℕ) := i % 70 / 35
def degree (i : ℕ) := i % 35 / 7 + 8
def common (i : ℕ) := i % 7
def m0 (i : ℕ) := 16 - degree i + 2*link i + common i
def m1 (i : ℕ) := degree i - 2*link i - 2*common i
def feasible (i : ℕ) :=
  Nat.ble (2 * link i + 2 * common i) (degree i) &&
    (Nat.beq (link i) 0 || Nat.ble (common i) 2)

def selected (c : Column) (i : ℕ) := if link i == 0 then c.free else c.edge
def weight (c : Column) (i : ℕ) := coefZG params c.prices i

def coeff (i : ℕ) (s : Shares) (j : ℕ) : ℤ :=
  -((m0 i : ℤ)*coefZG params s.zero j + (m1 i : ℤ)*coefZG params s.one j +
    (common i : ℤ)*coefZG params s.two j)

/-- Units of 1/1000, with a +1 offset for the product. -/
def left (i : ℕ) := if link i == 0 then 0 else 1370
def width (i : ℕ) := if link i == 0 then 1370 else 374
def loD (i : ℕ) :=
  if link i == 0 then 1000 + 744 * (common i - 1) else 1
def loN (i : ℕ) :=
  if link i == 0 then 273800 * common i
  else if common i == 0 then (if mode i == 0 then 1560 else 1600)
  else if common i == 1 && !(mode i == 0) then 1450 else 1370
def hiN (i : ℕ) :=
  if link i == 1 then 1744 else
  if mode i == 0 then (if common i == 0 then 920 else 1370)
  else if common i == 0 then 820 else if common i == 1 then 1250
  else if mode i == 1 then 1350 else 1370

def entries (c : Column) (i : ℕ) (w : Witness) : Bool :=
  allBelow (fun j => coefZG params w.poly j ==
    (coeff i (selected c i) j + (if j = 0 then c.loss - weight c i else 0))) 10

def stretch (i : ℕ) (w : Witness) : Bool :=
  Nat.ble (w.start * width i * loD i + 2^65 * left i * loD i) (2^65 * loN i) &&
  Nat.ble (2^65 * hiN i) (lastCut w.start w.cuts * width i + 2^65 * left i)

def row (c : Column) (i : ℕ) : Bool :=
  let w := c.proofs.getD i empty
  if feasible i then entries c i w &&
    (stretch i w && checkPoly params w.poly w.start w.cuts)
  else true

def valid (c : Column) := allBelow (row c) 210

end Thomson18.Prices
