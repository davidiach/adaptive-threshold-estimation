import ThresholdHC.SharpConstants.FiniteFlowData

/-!
Run every integer transition through the kernel. Splitting into blocks
keeps the largest individual reduction small during independent replay.
-/
namespace ThresholdHC.SharpConstants.FlowCheck

def Valid (w : ℕ → ℕ) := ∀ n < 1024, test n (w n) (w (n+1)) = true

def run (n : ℕ) := test n (word n) (word (n+1))

def span (a k : ℕ) := Nat.rec (motive := fun _ => Bool) true
  (fun i r => run (a+i) && r) k

def Block (a b : ℕ) := ∀ n, a ≤ n → n < b → run n = true

theorem checked (a k : ℕ) (h : span a k = true) : Block a (a+k) := by
  induction k with
  | zero => intro n hn he; omega
  | succ k ih =>
    change (run (a+k) && span a k) = true at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨hl, hr⟩ := h
    intro n hn he
    by_cases hnk : n = a+k
    · rw [hnk]; exact hl
    · exact ih hr n hn (by omega)

theorem join {a b c : ℕ} (u : Block a b) (v : Block b c) : Block a c := by
  intro n hn he
  rcases lt_or_ge n b with hu|hu
  · exact u n hn hu
  · exact v n hu he

set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

theorem block0 : Block 0 16 := checked 0 16 (by decide +kernel)
theorem block16 : Block 16 32 := checked 16 16 (by decide +kernel)
theorem block32 : Block 32 48 := checked 32 16 (by decide +kernel)
theorem block48 : Block 48 64 := checked 48 16 (by decide +kernel)
theorem block64 : Block 64 80 := checked 64 16 (by decide +kernel)
theorem block80 : Block 80 96 := checked 80 16 (by decide +kernel)
theorem block96 : Block 96 112 := checked 96 16 (by decide +kernel)
theorem block112 : Block 112 128 := checked 112 16 (by decide +kernel)
theorem block128 : Block 128 144 := checked 128 16 (by decide +kernel)
theorem block144 : Block 144 160 := checked 144 16 (by decide +kernel)
theorem block160 : Block 160 176 := checked 160 16 (by decide +kernel)
theorem block176 : Block 176 192 := checked 176 16 (by decide +kernel)
theorem block192 : Block 192 208 := checked 192 16 (by decide +kernel)
theorem block208 : Block 208 224 := checked 208 16 (by decide +kernel)
theorem block224 : Block 224 240 := checked 224 16 (by decide +kernel)
theorem block240 : Block 240 256 := checked 240 16 (by decide +kernel)
theorem block256 : Block 256 272 := checked 256 16 (by decide +kernel)
theorem block272 : Block 272 288 := checked 272 16 (by decide +kernel)
theorem block288 : Block 288 304 := checked 288 16 (by decide +kernel)
theorem block304 : Block 304 320 := checked 304 16 (by decide +kernel)
theorem block320 : Block 320 336 := checked 320 16 (by decide +kernel)
theorem block336 : Block 336 352 := checked 336 16 (by decide +kernel)
theorem block352 : Block 352 368 := checked 352 16 (by decide +kernel)
theorem block368 : Block 368 384 := checked 368 16 (by decide +kernel)
theorem block384 : Block 384 400 := checked 384 16 (by decide +kernel)
theorem block400 : Block 400 416 := checked 400 16 (by decide +kernel)
theorem block416 : Block 416 432 := checked 416 16 (by decide +kernel)
theorem block432 : Block 432 448 := checked 432 16 (by decide +kernel)
theorem block448 : Block 448 464 := checked 448 16 (by decide +kernel)
theorem block464 : Block 464 480 := checked 464 16 (by decide +kernel)
theorem block480 : Block 480 496 := checked 480 16 (by decide +kernel)
theorem block496 : Block 496 512 := checked 496 16 (by decide +kernel)
theorem block512 : Block 512 528 := checked 512 16 (by decide +kernel)
theorem block528 : Block 528 544 := checked 528 16 (by decide +kernel)
theorem block544 : Block 544 560 := checked 544 16 (by decide +kernel)
theorem block560 : Block 560 576 := checked 560 16 (by decide +kernel)
theorem block576 : Block 576 592 := checked 576 16 (by decide +kernel)
theorem block592 : Block 592 608 := checked 592 16 (by decide +kernel)
theorem block608 : Block 608 624 := checked 608 16 (by decide +kernel)
theorem block624 : Block 624 640 := checked 624 16 (by decide +kernel)
theorem block640 : Block 640 656 := checked 640 16 (by decide +kernel)
theorem block656 : Block 656 672 := checked 656 16 (by decide +kernel)
theorem block672 : Block 672 688 := checked 672 16 (by decide +kernel)
theorem block688 : Block 688 704 := checked 688 16 (by decide +kernel)
theorem block704 : Block 704 720 := checked 704 16 (by decide +kernel)
theorem block720 : Block 720 736 := checked 720 16 (by decide +kernel)
theorem block736 : Block 736 752 := checked 736 16 (by decide +kernel)
theorem block752 : Block 752 768 := checked 752 16 (by decide +kernel)
theorem block768 : Block 768 784 := checked 768 16 (by decide +kernel)
theorem block784 : Block 784 800 := checked 784 16 (by decide +kernel)
theorem block800 : Block 800 816 := checked 800 16 (by decide +kernel)
theorem block816 : Block 816 832 := checked 816 16 (by decide +kernel)
theorem block832 : Block 832 848 := checked 832 16 (by decide +kernel)
theorem block848 : Block 848 864 := checked 848 16 (by decide +kernel)
theorem block864 : Block 864 880 := checked 864 16 (by decide +kernel)
theorem block880 : Block 880 896 := checked 880 16 (by decide +kernel)
theorem block896 : Block 896 912 := checked 896 16 (by decide +kernel)
theorem block912 : Block 912 928 := checked 912 16 (by decide +kernel)
theorem block928 : Block 928 944 := checked 928 16 (by decide +kernel)
theorem block944 : Block 944 960 := checked 944 16 (by decide +kernel)
theorem block960 : Block 960 976 := checked 960 16 (by decide +kernel)
theorem block976 : Block 976 992 := checked 976 16 (by decide +kernel)
theorem block992 : Block 992 1008 := checked 992 16 (by decide +kernel)
theorem block1008 : Block 1008 1024 := checked 1008 16 (by decide +kernel)

theorem valid : Valid word := by
  intro n hn
  exact
    (join (join (join (join (join (join block0 block16) (join block32 block48)) (join (join block64 block80) (join block96 block112))) (join (join (join block128 block144) (join block160 block176)) (join (join block192 block208) (join block224 block240))))
    (join (join (join (join block256 block272) (join block288 block304)) (join (join block320 block336) (join block352 block368))) (join (join (join block384 block400) (join block416 block432)) (join (join block448 block464) (join block480 block496)))))
    (join (join (join (join (join block512 block528) (join block544 block560)) (join (join block576 block592) (join block608 block624))) (join (join (join block640 block656) (join block672 block688)) (join (join block704 block720) (join block736 block752))))
    (join (join (join (join block768 block784) (join block800 block816)) (join (join block832 block848) (join block864 block880))) (join (join (join block896 block912) (join block928 block944)) (join (join block960 block976) (join block992 block1008)))))) n (Nat.zero_le n) hn

end ThresholdHC.SharpConstants.FlowCheck
