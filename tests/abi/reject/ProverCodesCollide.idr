-- SPDX-License-Identifier: MPL-2.0
-- refused: Mismatch between: 112 and 8.

||| Reject fixture: two backends must not pass for one. Identical to
||| ../accept/ProverCodesDistinct.idr except that the second backend is MizAR.
module ProverCodesCollide

import EchidnaABI.ProverCode

%default total

sameCode : backendToU8 Mizar = backendToU8 MizAR
sameCode = Refl

sameBackend : Mizar = MizAR
sameBackend = backendToU8Injective Mizar MizAR sameCode
