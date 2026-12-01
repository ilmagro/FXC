{-# OPTIONS --cubical-compatible --safe #-}
{-# OPTIONS -WnoUnsupportedIndexedMatch #-}

open import Agda.Builtin.Equality
open import Prelude.Dec
open import Prelude.Equality
open import Prelude.List
open import Prelude.Logic

module Prelude.Nat where

open import Agda.Builtin.Nat renaming (Nat to ℕ) public

_≟ℕ_ : (m n : ℕ) → Dec (m ≡ n)
zero  ≟ℕ zero  = yes refl
zero  ≟ℕ suc n = no λ ()
suc m ≟ℕ zero  = no λ ()
suc m ≟ℕ suc n with m ≟ℕ n
... | yes refl = yes refl
... | no  m≢m  = no λ where
                      refl → m≢m refl

instance
  DecEqℕ : DecEq ℕ
  _≟_ ⦃ DecEqℕ ⦄ = _≟ℕ_

data _≤_ : ℕ → ℕ → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

≤-refl : ∀ n → n ≤ n
≤-refl zero    = z≤n
≤-refl (suc n) = s≤s (≤-refl n)

≤-trans : ∀ {a b c} → a ≤ b → b ≤ c → a ≤ c
≤-trans z≤n     _       = z≤n
≤-trans (s≤s p) (s≤s q) = s≤s (≤-trans p q)

suc-n≰n : ∀ n → ¬ (suc n ≤ n)
suc-n≰n (suc n) (s≤s p) = suc-n≰n n p

max : ℕ → ℕ → ℕ
max zero    n       = n
max (suc m) zero    = suc m
max (suc m) (suc n) = suc (max m n)

≤-maxˡ : ∀ m n → m ≤ max m n
≤-maxˡ zero    _       = z≤n
≤-maxˡ (suc m) zero    = ≤-refl (suc m)
≤-maxˡ (suc m) (suc n) = s≤s (≤-maxˡ m n)

≤-maxʳ : ∀ m n → n ≤ max m n
≤-maxʳ zero    n       = ≤-refl n
≤-maxʳ (suc m) zero    = z≤n
≤-maxʳ (suc m) (suc n) = s≤s (≤-maxʳ m n)

maxList : List ℕ → ℕ
maxList []       = zero
maxList (x ∷ xs) = max x (maxList xs)

∈→≤max : ∀ {x xs} → x ∈ xs → x ≤ maxList xs
∈→≤max {xs = _ ∷ xs} here         = ≤-maxˡ _ (maxList xs)
∈→≤max {xs = _ ∷ xs} (there x∈xs) = ≤-trans (∈→≤max x∈xs) (≤-maxʳ _ (maxList xs))

freshℕ : List ℕ → ℕ
freshℕ xs = suc (maxList xs)

freshℕ-∉ : ∀ xs → ¬ (freshℕ xs ∈ xs)
freshℕ-∉ xs p = suc-n≰n (maxList xs) (∈→≤max p)
