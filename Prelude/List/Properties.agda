{-# OPTIONS --cubical-compatible --safe #-}
{-# OPTIONS -WnoUnsupportedIndexedMatch #-}

open import Agda.Primitive
open import Prelude.Dec
open import Prelude.Equality
open import Prelude.List.Base
open import Prelude.Logic

module Prelude.List.Properties where

data All {𝑎 𝑝} {A : Set 𝑎} (P : A → Set 𝑝) : List A → Set (𝑎 ⊔ 𝑝) where
  []  : All P []
  _∷_ : ∀ {x xs} → P x → All P xs → All P (x ∷ xs)

data _∈_ {𝑎} {A : Set 𝑎} (x : A) : List A → Set 𝑎 where
  here  : ∀ {xs} → x ∈ (x ∷ xs)
  there : ∀ {y xs} → x ∈ xs → x ∈ (y ∷ xs)

_⊆_ : ∀ {𝑎} {A : Set 𝑎} → List A → List A → Set 𝑎
xs ⊆ ys = ∀ {x} → x ∈ xs → x ∈ ys

∈-++ : ∀ {𝑎} {A : Set 𝑎} {x : A} {xs ys : List A} → x ∈ (xs ++ ys) → x ∈ xs ⊎ x ∈ ys
∈-++ {xs = []}     x∈ys             = inr x∈ys
∈-++ {xs = _ ∷ xs} here             = inl here
∈-++ {xs = _ ∷ xs} (there x∈xs++ys) = ⊎-elim (λ x∈xs → inl (there x∈xs)) inr (∈-++ x∈xs++ys)

∈-++ˡ : ∀ {𝑎} {A : Set 𝑎} {x : A} {xs ys : List A} → x ∈ xs → x ∈ (xs ++ ys)
∈-++ˡ here         = here
∈-++ˡ (there x∈xs) = there (∈-++ˡ x∈xs)

∈-++ʳ : ∀ {𝑎} {A : Set 𝑎} {x : A} {xs ys : List A} → x ∈ ys → x ∈ (xs ++ ys)
∈-++ʳ {xs = []}     x∈ys = x∈ys
∈-++ʳ {xs = _ ∷ xs} x∈ys = there (∈-++ʳ x∈ys)

∉[] : ∀ {𝑎} {A : Set 𝑎} {x : A} → ¬ (x ∈ [])
∉[] ()

⊆[]→≡[] : ∀ {𝑎} {A : Set 𝑎} {xs : List A} → xs ⊆ [] → xs ≡ []
⊆[]→≡[] {xs = []}    _ = refl
⊆[]→≡[] {xs = _ ∷ _} p = ⊥-elim (∉[] (p here))

module _ {𝑎} {A : Set 𝑎} ⦃ _ : DecEq A ⦄ where

  remove : A → List A → List A
  remove x [] = []
  remove x (y ∷ ys) with x ≟ y
  ... | yes _ = remove x ys
  ... | no  _ = y ∷ remove x ys

  _∖_ : List A → List A → List A
  xs ∖ []       = xs
  xs ∖ (y ∷ ys) = remove y (xs ∖ ys)

  _∈?_ : (x : A) (ys : List A) → Dec (x ∈ ys)
  _∈?_ x []       = no λ ()
  _∈?_ x (y ∷ ys) with x ≟ y
  ... | yes refl = yes here
  ... | no  x≢y  with x ∈? ys
  ...     | yes x∈ys = yes (there x∈ys)
  ...     | no  x∉ys = no λ where
                            here         → x≢y refl
                            (there x∈ys) → x∉ys x∈ys

  ∈-remove : ∀ {x y : A} {xs : List A} → x ∈ remove y xs → x ∈ xs × ¬ (x ≡ y)
  ∈-remove {y = y} {xs = x' ∷ xs} p with y ≟ x'
  ... | yes _ = let (x∈xs , x≢y) = ∈-remove p in there x∈xs , x≢y
  ... | no  y≢x' with p
  ...     | here    = here , λ x'≡y → y≢x' (sym x'≡y)
  ...     | there q = let (x∈xs , x≢y) = ∈-remove q in there x∈xs , x≢y

  ∈-remove⁺ : ∀ {x y : A} {xs : List A} → x ∈ xs → ¬ (x ≡ y) → x ∈ remove y xs
  ∈-remove⁺ {x = x} {y = y}               here          x≢y with y ≟ x
  ... | yes y≡x = ⊥-elim (x≢y (sym y≡x))
  ... | no  _   = here
  ∈-remove⁺         {y = y} {xs = x' ∷ xs} (there x∈xs) x≢y with y ≟ x'
  ... | yes _   = ∈-remove⁺ x∈xs x≢y
  ... | no  _   = there (∈-remove⁺ x∈xs x≢y)

  ∈-∖ : ∀ {x : A} {xs ys : List A} → x ∈ (xs ∖ ys) → (x ∈ xs) × ¬ (x ∈ ys)
  ∈-∖ {ys = []}     p = p , λ ()
  ∈-∖ {ys = y ∷ ys} p = let (x∈xs∖ys , x≢y)  = ∈-remove p
                            (x∈xs    , x∉ys) = ∈-∖ x∈xs∖ys
                        in x∈xs , λ where
                                    here         → x≢y refl
                                    (there x∈ys) → x∉ys x∈ys

  ∈-∖⁺ : ∀ {x : A} {xs ys : List A} → x ∈ xs → ¬ (x ∈ ys) → x ∈ (xs ∖ ys)
  ∈-∖⁺ {ys = []}     x∈xs _ = x∈xs
  ∈-∖⁺ {ys = y ∷ ys} x∈xs p = ∈-remove⁺ (∈-∖⁺ x∈xs (λ x∈ys → p (there x∈ys)))
                                        λ where
                                          refl → p here
