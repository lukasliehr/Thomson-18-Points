import T18.OrderedRowsBasis

/-! C11. Row tables for one chord interval, checked in the kernel on natural numbers
(`Init` and the Lean4CAP kernels only).

A table has seven columns. A column is one natural number with 448 lanes of 64 bits: lane
`14 s + j` belongs to row `j` of segment `s`, and holds the entry plus `2^28`.

Kernel cost. The kernel keeps evaluated terms in a table whose key for a numeral is its low
32 bits. Numerals that are multiples of `2^32` therefore all fall on one key, and a term that
contains only such numerals is searched for in a chain that grows with every row: the first
version of this checker spent 4.4 s on a table, nine tenths of it in that search. Here only
the values `5^(9(13-k)) * m_k` are fixed as numerals (`frc`); they have arbitrary low bits.
The powers of `2^14` are applied where a value is used, inside terms that also contain the
lane number. -/
namespace Thomson18.Ordered.Fast
open CAP CAP.Enum
noncomputable section

structure Tab where
  c0 : Nat
  c1 : Nat
  c2 : Nat
  c3 : Nat
  c4 : Nat
  c5 : Nat
  c6 : Nat

/-- Grid point `s` of the interval from `lo` to `hi`, times 32. -/
def knot (lo hi s : Nat) : Nat := Nat.add (Nat.mul (Nat.sub 32 s) lo) (Nat.mul s hi)

/-- `p - 2^28` is the floor of `2^26 (pos - neg) / den`; `off = 2^28 den`. -/
def test (p den off pos neg : Nat) : Bool :=
  Nat.ble (Nat.add (Nat.mul p den) (Nat.mul 67108864 neg)) (Nat.add (Nat.mul 67108864 pos) off) &&
  Nat.ble (Nat.add (Nat.mul 67108864 pos) off)
    (Nat.add (Nat.add (Nat.mul p den) (Nat.mul 67108864 neg)) den)

def tests (T : Tab) (n base den off s1 s3 s5 s7 s9 s11 s13 : Nat) : Bool :=
  Nat.blt 0 den &&
  Nat.ble (Nat.mul (slot 64 T.c0 n) den) (Nat.add (Nat.mul 67108864 base) off) &&
  test (slot 64 T.c1 n) den off (Nat.mul 512 s3) (Nat.mul 1024 s1) &&
  test (slot 64 T.c2 n) den off (Nat.mul 1536 s3) (Nat.add (Nat.mul 1024 s1) (Nat.mul 384 s5)) &&
  test (slot 64 T.c3 n) den off (Nat.add (Nat.mul 3072 s3) (Nat.mul 320 s7))
    (Nat.add (Nat.mul 1024 s1) (Nat.mul 1920 s5)) &&
  test (slot 64 T.c4 n) den off (Nat.add (Nat.mul 5120 s3) (Nat.mul 2240 s7))
    (Nat.add (Nat.mul 1024 s1) (Nat.add (Nat.mul 5760 s5) (Nat.mul 280 s9))) &&
  test (slot 64 T.c5 n) den off
    (Nat.add (Nat.mul 7680 s3) (Nat.add (Nat.mul 8960 s7) (Nat.mul 252 s11)))
    (Nat.add (Nat.mul 1024 s1) (Nat.add (Nat.mul 13440 s5) (Nat.mul 2520 s9))) &&
  test (slot 64 T.c6 n) den off
    (Nat.add (Nat.mul 10752 s3) (Nat.add (Nat.mul 26880 s7) (Nat.mul 2772 s11)))
    (Nat.add (Nat.mul 1024 s1) (Nat.add (Nat.mul 26880 s5)
      (Nat.add (Nat.mul 12600 s9) (Nat.mul 231 s13))))

def rowOK (T : Tab) (a b n j : Nat) : Bool :=
  frc (Nat.mul P12 (m1 a b j)) fun u1 =>
  frc (Nat.mul P10 (m3 a b j)) fun u3 =>
  frc (Nat.mul P8 (m5 a b j)) fun u5 =>
  frc (Nat.mul P6 (m7 a b j)) fun u7 =>
  frc (Nat.mul P4 (m9 a b j)) fun u9 =>
  frc (Nat.mul P2 (m11 a b j)) fun u11 =>
  frc (m13 a b j) fun u13 =>
    tests T n (Nat.mul (Nat.mul 512 E13) (m0 a b j))
      (Nat.mul 512 (Nat.shiftLeft u1 168))
      (Nat.mul 268435456 (Nat.mul 512 (Nat.shiftLeft u1 168)))
      (Nat.shiftLeft u1 168) (Nat.shiftLeft u3 140) (Nat.shiftLeft u5 112)
      (Nat.shiftLeft u7 84) (Nat.shiftLeft u9 56) (Nat.shiftLeft u11 28) u13

def segOK (T : Tab) (lo hi s : Nat) : Bool :=
  frc (knot lo hi s) fun a => frc (knot lo hi (Nat.add s 1)) fun b =>
    allBelow (fun j => rowOK T a b (Nat.add (Nat.mul 14 s) j) j) 14

def tableOK (T : Tab) (lo hi : Nat) : Bool := allBelow (fun s => segOK T lo hi s) 32

end
end Thomson18.Ordered.Fast
