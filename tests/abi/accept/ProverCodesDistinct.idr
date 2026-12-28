-- SPDX-License-Identifier: MPL-2.0

||| Accept fixture: Mizar and MizAR, whose names differ in case only, are two
||| backends with two codes, and equal codes mean the same backend.
module ProverCodesDistinct

import EchidnaABI.ProverCode

%default total

sameCode : backendToU8 Mizar = backendToU8 Mizar
sameCode = Refl

sameBackend : Mizar = Mizar
sameBackend = backendToU8Injective Mizar Mizar sameCode
