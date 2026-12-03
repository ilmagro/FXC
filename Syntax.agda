{-# OPTIONS --cubical-compatible --safe #-}

open import Agda.Primitive
open import Prelude.Dec
open import Prelude.List
open import Prelude.Logic

module Syntax {𝑐 𝑑 𝑜 𝑠 𝑣}
              (Constructor : Set 𝑐)
              (Device      : Set 𝑑)
              (Operator    : Set 𝑜)
              (Sensor      : Set 𝑠)
              (Var         : Set 𝑣)
              (fresh       : List Var → Var)
              (fresh-∉     : ∀ xs → ¬ (fresh xs ∈ xs))
              ⦃ _          : DecEq Var ⦄ where

open import Syntax.Base   Constructor Device Operator Sensor Var               public
open import Syntax.Closed Constructor Device Operator Sensor Var               public
open import Syntax.Sugar  Constructor Device Operator Sensor Var fresh fresh-∉ public
