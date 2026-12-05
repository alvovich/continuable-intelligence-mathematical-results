import EightBound.Statement

/-! # Tables

The tables are packed in natural numbers. Nothing about them is assumed: every property that is used
is verified by the kernel in `EightBound.Checks`.
-/

set_option autoImplicit false

namespace EightBound

/-- A number from its digits in base `2^320`, the lowest first. -/
def packed : List ℕ → ℕ
  | [] => 0
  | c :: cs => c + 2 ^ 320 * packed cs

/-- The digit number `n` of `N` in base `2^w`. -/
def digit (N w n : ℕ) : ℕ := N / 2 ^ (w * n) % 2 ^ w

/-- The coefficients of the 120 positive roots in the simple roots, three bits each. -/
def cfN : ℕ := packed [
    0x1229cada249240249208049240049208009240009208001240001208000240000208000040000008,
    0x144829cad229cb1a24920024924804920004924800920000924800120000124800020000024829cb,
    0x4800004a44800800000a44829c8d229cd1a24900024944804900004944800900000944800100000,
    0xd22e5d1a2000002924482938d22a5d1a24000025244804000005244829b8d229dd1a24800024a448,
    0xb89129b8d105269105368929c89129c8d105369129cad10538910538d129cad90538d24e5d1a2538,
    0x29368904a44904a48929369104a6892938912938d104a69129b68905244905248929b69105268929,
    0x8925369100a6892538912538d100a691049241292449292489049249292689049449049489292691,
    0x144900148924a69100924125244925248900924925268900944900948925269125368900a44900a4,
    0x24924100000100004124924900024124944924948900024900124124a44924a48900124924a68900]

/-- The permutations of the lines by the simple reflections, seven bits each. -/
def permN : ℕ := packed [
    0x6c682a94ee4f392de7a890f23f48ee237a9d982fd0ad427908ec1fc06b8ee2ab88ce1b784e60ba80,
    0x769ad812caa94a67a8d09e9a6cc97298c88eb22c487095c07ef91bc32e9b8c72dacb4675a4b05f99,
    0x5040cc192c5ca15244c8111c3c08017d8096068388e0aa3690d66b4e80ebb292c6730e0be92edcb,
    0xf9ebf70e9cbb6ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c366860d142c4090c1c2,
    0xfd1ab4ebc99b2e7c18b0e3b97aedfb16acdba95aad7a14a8d3993a6cf912a4cb891a2c7810a0c378,
    0x90a03e78e9c366868c16284880e182840608c982e58a9426488901e38080e9dbaf7e1cb8f3d9bb6e,
    0x9f3674c97265488f1634487061407ef5f3c76e5d386ed9ab466c98b05eb96ac56a94a84e992a4468,
    0x2840200182efd7b74e7c7970dfb776cd7a7568cf97364c787160bf76f5cb766d58af56b54a746950,
    0x6c98b05eb96ac56a94a84e992a43260b962a5099222411a24280f9e3a70d9a1e3868c16284880e18,
    0xe0bf7addabb72cd8af5a9d2ab528d09f3a5ca9b324c88f1a1c28b120c07ef9dba7af1cb86ed9ab46,
    0x58a94264878e224068c16284880e181820a10080efdb9f2ebd38f0dfbb5eadbb34e8cf9b1e2cb930,
    0x47ef9ebc870a0c076e9cb86ed9ab466c98b05eb96ac46890a03e78e9c56a94a84e992a43668c982e,
    0xb6ece7cb8f0d7ab4e8cf9b2e4bf7aedcc78b0e0b76acd8af5aad49f3a6cca74a8d0972a4c88f1a2c,
    0x5ab12a446890a03e78d9a3a70c982e58a9422409921e3868c16284880a103860608080efdbaf4dfb,
    0xad4a74a8d08f1a2c4870a0c09f3a6cc972a4c87ef9ebc76e9cb86ed9ab466c95aa52a13a662c17ae,
    0x62838612202840608080efdbaf4e7cb8f0cf9b2e4c78b0e0dfbb6ecd7ab4e8bf7aedcb76acd8af5a,
    0xb86ed98b05eb9ab466c96ac56a94a84a913a646890a03a70f9e3668c982e589922a508901e3868c1,
    0x5aad4a74a8d09f3a6cc972a4c8cf9b2e4c78b0e0bf7aedcb76acd88f1a2c4870a0c07ef9ebc76e9c,
    0xc3668c982a50b9626488901e3868c122058a0e182840608080efdbaf4e7cb8f0dfbb6ecd7ab4e8af,
    0xa4e88f9b2c4c70a0e0bef9edc776acb86ad1bb666c98b05ab17ae56a93a652a12a44688f9e4280e9,
    0xafdbad4e74a8f0df3a6ec97ab4c8cf1a2e4878b0c07f7aebcb6e9cd8ef5aaf4a7cb8d09fbb6ccd72]

/-- The entries of the Cartan matrix plus one, two bits each. -/
def cartN : ℕ := 0xc55531554c55531554c15534551d5547

/-- The indices of the simple roots, seven bits each. -/
def sigN : ℕ := 0x66b529b1e04076

/-- The pairs `i < j`, three bits for each member. -/
def pairN : ℕ := 0xfbdd7cd2cef3ae3eb2aa26b9c69859478c28818408

/-- The doubled coordinates of the simple roots plus two, three bits each. -/
def rsN : ℕ := 0x5024924a04924940924928124925024924a04924a464924b

/-- The first sign vector that attains the bound: bit one stands for the sign plus. -/
def aN : ℕ := 0xfffffffffffffffffffdff7f77faef

/-- The second sign vector that attains the bound. -/
def bN : ℕ := 0xbffffffffffffffff75f5dd7dd7fba

/-- The coefficient of the root `l` at the simple root `i`. -/
def cf (l : Fin 120) (i : Fin 8) : ℕ := digit cfN 3 (8 * l.1 + i.1)

/-- The coefficients of a root as integers. -/
def cz (l : Fin 120) (i : Fin 8) : ℤ := (cf l i : ℤ)

/-- The height of a root. -/
def ht (l : Fin 120) : ℤ :=
  cz l 0 + cz l 1 + cz l 2 + cz l 3 + cz l 4 + cz l 5 + cz l 6 + cz l 7

/-- The entries of the Cartan matrix. -/
def entry (i j : Fin 8) : ℤ := (digit cartN 2 (8 * i.1 + j.1) : ℤ) - 1

/-- The Cartan matrix. -/
def cart : Matrix (Fin 8) (Fin 8) ℤ := Matrix.of entry

/-- The line of the simple root `i`. -/
def sig (i : Fin 8) : Fin 120 := Fin.ofNat 120 (digit sigN 7 i.1)

/-- The permutation of the lines by the simple reflection `i`. -/
def perm (i : Fin 8) (l : Fin 120) : Fin 120 := Fin.ofNat 120 (digit permN 7 (120 * i.1 + l.1))

/-- The doubled coordinates of the simple root `i`. -/
def simple (i c : Fin 8) : ℤ := (digit rsN 3 (8 * i.1 + c.1) : ℤ) - 2

/-- The smaller member of the pair number `k`. -/
def fstOf (k : ℕ) : Fin 8 := Fin.ofNat 8 (digit pairN 3 (2 * k))

/-- The larger member of the pair number `k`. -/
def sndOf (k : ℕ) : Fin 8 := Fin.ofNat 8 (digit pairN 3 (2 * k + 1))

theorem fst_lt_snd : ∀ k : Fin 28, fstOf k.1 < sndOf k.1 := by decide +kernel

/-- The line number `n`. -/
def idx (n : Fin 120) : Line :=
  if h : n.1 < 56 then
    Sum.inl (⟨(fstOf (n.1 / 2), sndOf (n.1 / 2)), fst_lt_snd ⟨n.1 / 2, by omega⟩⟩,
      n.1 % 2 == 0)
  else Sum.inr ⟨n.1 - 56, by omega⟩

/-- The number of a line. -/
def number : Line → ℕ
  | Sum.inl l => 2 * (l.1.1.1.1 * (15 - l.1.1.1.1) / 2 + l.1.1.2.1 - l.1.1.1.1 - 1) +
      if l.2 then 0 else 1
  | Sum.inr n => 56 + n.1

/-- The doubled coordinates of a root. -/
def root : Line → Fin 8 → ℤ
  | Sum.inl l, c => if c = l.1.1.2 then 2 else if c = l.1.1.1 then (if l.2 then 2 else -2) else 0
  | Sum.inr n, c => halfSpin n c

/-- A sign from a bit. -/
def signOf (N : ℕ) (l : Fin 120) : ℤ := if N.testBit l.1 then 1 else -1

end EightBound
