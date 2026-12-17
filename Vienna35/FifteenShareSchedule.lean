module
public import Vienna35.FifteenRankArithmetic

@[expose] public section
namespace Vienna35.Fifteen

/-- One graph label for each factor, with its integer mass. The binary
rank-four eigenspace label is independent and assigned after this schedule. -/
abbrev SharedLabel := Nat × Nat × Nat × Nat

def shareMarginal (l : List SharedLabel) (f : SharedLabel → Nat) (j : Nat) : Nat :=
  (l.filter fun p => f p == j).foldl (fun s p => s + p.2.2.2) 0

def verifyShare (l : List SharedLabel) (N nx ny nz : Nat) : Bool :=
  (l.foldl (fun s p => s+p.2.2.2) 0 == N) &&
  l.all (fun p => p.1 < nx && p.2.1 < ny && p.2.2.1 < nz && 0 < p.2.2.2) &&
  (List.range nx).all (fun j => shareMarginal l Prod.fst j * nx == N) &&
  (List.range ny).all (fun j => shareMarginal l (fun p => p.2.1) j * ny == N) &&
  (List.range nz).all (fun j => shareMarginal l (fun p => p.2.2.1) j * nz == N)

def schedule_1 : List SharedLabel := [(0, 0, 0, 1)]
theorem schedule_1_verified : verifyShare schedule_1 1 1 1 1 = true ∧
    schedule_1.length * 1 = 1 := by decide +kernel
def schedule_2 : List SharedLabel := [(0, 0, 0, 1), (1, 0, 0, 1)]
theorem schedule_2_verified : verifyShare schedule_2 2 2 1 1 = true ∧
    schedule_2.length * 4 = 8 := by decide +kernel
def schedule_3 : List SharedLabel := [(0, 0, 0, 1), (0, 1, 0, 1), (0, 2, 0, 1), (0, 3, 0, 1), (0, 4, 0, 1), (0, 5, 0, 1), (0, 6, 0, 1), (0, 7, 0, 1), (0, 8, 0, 1), (0, 9, 0, 1), (0, 10, 0, 1), (0, 11, 0, 1), (0, 12, 0, 1), (0, 13, 0, 1), (0, 14, 0, 1), (0, 15, 0, 1), (0, 16, 0, 1), (0, 17, 0, 1), (0, 18, 0, 1), (0, 19, 0, 1), (0, 20, 0, 1), (0, 21, 0, 1), (0, 22, 0, 1), (0, 23, 0, 1), (0, 24, 0, 1), (0, 25, 0, 1), (0, 26, 0, 1)]
theorem schedule_3_verified : verifyShare schedule_3 27 1 27 1 = true ∧
    schedule_3.length * 1 = 27 := by decide +kernel
def schedule_4 : List SharedLabel := [(0, 0, 0, 1), (1, 0, 0, 1), (2, 0, 0, 1), (3, 0, 0, 1), (4, 0, 0, 1), (5, 0, 0, 1), (6, 0, 0, 1), (7, 0, 0, 1), (8, 0, 0, 1), (9, 0, 0, 1), (10, 0, 0, 1), (11, 0, 0, 1), (12, 0, 0, 1), (13, 0, 0, 1), (14, 0, 0, 1), (15, 0, 0, 1)]
theorem schedule_4_verified : verifyShare schedule_4 16 16 1 1 = true ∧
    schedule_4.length * 1 = 16 := by decide +kernel
def schedule_5 : List SharedLabel := [(0, 0, 0, 1), (0, 0, 1, 1), (0, 0, 2, 1), (0, 0, 3, 1), (0, 0, 4, 1)]
theorem schedule_5_verified : verifyShare schedule_5 5 1 1 5 = true ∧
    schedule_5.length * 1 = 5 := by decide +kernel
def schedule_6 : List SharedLabel := [(0, 0, 0, 2), (0, 1, 0, 2), (0, 2, 0, 2), (0, 3, 0, 2), (0, 4, 0, 2), (0, 5, 0, 2), (0, 6, 0, 2), (0, 7, 0, 2), (0, 8, 0, 2), (0, 9, 0, 2), (0, 10, 0, 2), (0, 11, 0, 2), (0, 12, 0, 2), (0, 13, 0, 1), (1, 13, 0, 1), (1, 14, 0, 2), (1, 15, 0, 2), (1, 16, 0, 2), (1, 17, 0, 2), (1, 18, 0, 2), (1, 19, 0, 2), (1, 20, 0, 2), (1, 21, 0, 2), (1, 22, 0, 2), (1, 23, 0, 2), (1, 24, 0, 2), (1, 25, 0, 2), (1, 26, 0, 2)]
theorem schedule_6_verified : verifyShare schedule_6 54 2 27 1 = true ∧
    schedule_6.length * 4 = 112 := by decide +kernel
def schedule_10 : List SharedLabel := [(0, 0, 0, 2), (0, 0, 1, 2), (0, 0, 2, 1), (1, 0, 2, 1), (1, 0, 3, 2), (1, 0, 4, 2)]
theorem schedule_10_verified : verifyShare schedule_10 10 2 1 5 = true ∧
    schedule_10.length * 4 = 24 := by decide +kernel
def schedule_12 : List SharedLabel := [(0, 0, 0, 16), (0, 1, 0, 11), (1, 1, 0, 5), (1, 2, 0, 16), (1, 3, 0, 6), (2, 3, 0, 10), (2, 4, 0, 16), (2, 5, 0, 1), (3, 5, 0, 15), (3, 6, 0, 12), (4, 6, 0, 4), (4, 7, 0, 16), (4, 8, 0, 7), (5, 8, 0, 9), (5, 9, 0, 16), (5, 10, 0, 2), (6, 10, 0, 14), (6, 11, 0, 13), (7, 11, 0, 3), (7, 12, 0, 16), (7, 13, 0, 8), (8, 13, 0, 8), (8, 14, 0, 16), (8, 15, 0, 3), (9, 15, 0, 13), (9, 16, 0, 14), (10, 16, 0, 2), (10, 17, 0, 16), (10, 18, 0, 9), (11, 18, 0, 7), (11, 19, 0, 16), (11, 20, 0, 4), (12, 20, 0, 12), (12, 21, 0, 15), (13, 21, 0, 1), (13, 22, 0, 16), (13, 23, 0, 10), (14, 23, 0, 6), (14, 24, 0, 16), (14, 25, 0, 5), (15, 25, 0, 11), (15, 26, 0, 16)]
theorem schedule_12_verified : verifyShare schedule_12 432 16 27 1 = true ∧
    schedule_12.length * 1 = 42 := by decide +kernel
def schedule_15 : List SharedLabel := [(0, 0, 0, 5), (0, 1, 0, 5), (0, 2, 0, 5), (0, 3, 0, 5), (0, 4, 0, 5), (0, 5, 0, 2), (0, 5, 1, 3), (0, 6, 1, 5), (0, 7, 1, 5), (0, 8, 1, 5), (0, 9, 1, 5), (0, 10, 1, 4), (0, 10, 2, 1), (0, 11, 2, 5), (0, 12, 2, 5), (0, 13, 2, 5), (0, 14, 2, 5), (0, 15, 2, 5), (0, 16, 2, 1), (0, 16, 3, 4), (0, 17, 3, 5), (0, 18, 3, 5), (0, 19, 3, 5), (0, 20, 3, 5), (0, 21, 3, 3), (0, 21, 4, 2), (0, 22, 4, 5), (0, 23, 4, 5), (0, 24, 4, 5), (0, 25, 4, 5), (0, 26, 4, 5)]
theorem schedule_15_verified : verifyShare schedule_15 135 1 27 5 = true ∧
    schedule_15.length * 1 = 31 := by decide +kernel
def schedule_20 : List SharedLabel := [(0, 0, 0, 5), (1, 0, 0, 5), (2, 0, 0, 5), (3, 0, 0, 1), (3, 0, 1, 4), (4, 0, 1, 5), (5, 0, 1, 5), (6, 0, 1, 2), (6, 0, 2, 3), (7, 0, 2, 5), (8, 0, 2, 5), (9, 0, 2, 3), (9, 0, 3, 2), (10, 0, 3, 5), (11, 0, 3, 5), (12, 0, 3, 4), (12, 0, 4, 1), (13, 0, 4, 5), (14, 0, 4, 5), (15, 0, 4, 5)]
theorem schedule_20_verified : verifyShare schedule_20 80 16 1 5 = true ∧
    schedule_20.length * 1 = 20 := by decide +kernel
def schedule_30 : List SharedLabel := [(0, 0, 0, 10), (0, 1, 0, 10), (0, 2, 0, 10), (0, 3, 0, 10), (0, 4, 0, 10), (0, 5, 0, 4), (0, 5, 1, 6), (0, 6, 1, 10), (0, 7, 1, 10), (0, 8, 1, 10), (0, 9, 1, 10), (0, 10, 1, 8), (0, 10, 2, 2), (0, 11, 2, 10), (0, 12, 2, 10), (0, 13, 2, 5), (1, 13, 2, 5), (1, 14, 2, 10), (1, 15, 2, 10), (1, 16, 2, 2), (1, 16, 3, 8), (1, 17, 3, 10), (1, 18, 3, 10), (1, 19, 3, 10), (1, 20, 3, 10), (1, 21, 3, 6), (1, 21, 4, 4), (1, 22, 4, 10), (1, 23, 4, 10), (1, 24, 4, 10), (1, 25, 4, 10), (1, 26, 4, 10)]
theorem schedule_30_verified : verifyShare schedule_30 270 2 27 5 = true ∧
    schedule_30.length * 4 = 128 := by decide +kernel
def schedule_60 : List SharedLabel := [(0, 0, 0, 80), (0, 1, 0, 55), (1, 1, 0, 25), (1, 2, 0, 80), (1, 3, 0, 30), (2, 3, 0, 50), (2, 4, 0, 80), (2, 5, 0, 5), (3, 5, 0, 27), (3, 5, 1, 48), (3, 6, 1, 60), (4, 6, 1, 20), (4, 7, 1, 80), (4, 8, 1, 35), (5, 8, 1, 45), (5, 9, 1, 80), (5, 10, 1, 10), (6, 10, 1, 54), (6, 10, 2, 16), (6, 11, 2, 65), (7, 11, 2, 15), (7, 12, 2, 80), (7, 13, 2, 40), (8, 13, 2, 40), (8, 14, 2, 80), (8, 15, 2, 15), (9, 15, 2, 65), (9, 16, 2, 16), (9, 16, 3, 54), (10, 16, 3, 10), (10, 17, 3, 80), (10, 18, 3, 45), (11, 18, 3, 35), (11, 19, 3, 80), (11, 20, 3, 20), (12, 20, 3, 60), (12, 21, 3, 48), (12, 21, 4, 27), (13, 21, 4, 5), (13, 22, 4, 80), (13, 23, 4, 50), (14, 23, 4, 30), (14, 24, 4, 80), (14, 25, 4, 25), (15, 25, 4, 55), (15, 26, 4, 80)]
theorem schedule_60_verified : verifyShare schedule_60 2160 16 27 5 = true ∧
    schedule_60.length * 1 = 46 := by decide +kernel

#print axioms Vienna35.Fifteen.schedule_60_verified
#print axioms Vienna35.Fifteen.schedule_30_verified
end Vienna35.Fifteen
