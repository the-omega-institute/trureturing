using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.PhysicalCap;

internal sealed class CFMPSeamCollarDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Opposite-side collars from a common face Gram",
        H("Opposite-side collars from a common face Gram"), Blocks(
            Describe.Lean(DescribeId.Create("cfmp-seam-open-radial-metric"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPSeamCollar.open_metric_collar"),
                H("The opposite-side collar map preserves the normalized Gram pairing"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The shared face block supplies the common tangential projection. Strictly negative face and full Gram determinants make the two remaining normal squares positive. A negative square-root ratio reverses the omitted coordinate, fixes every point of the shared face, and defines mutually inverse extensions. On an open neighborhood of the strict face point, the target half is precisely the opposite signed half; the normalized Gram pairing agrees across the extension. Its hyperbolic distance interpretation also requires a Lorentzian form and points on one time sheet."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cfmp-seam-actual-center"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPSeamCollar.actual_hyperideal_face_center_collar"),
                H("The barycentric center supplies the strict point in a hyperideal face"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For the literal three-by-three face block with its three length coshes greater than one, the face determinant is negative and the common barycentric center obeys every strict nonincident truncation condition. No independent center witness is needed."))), DescribeRole.Theorem),
            Paragraph(Text("For arbitrary real `x, o, a, b, d, e`, the length labels are `01 = x`, `23 = o`, `02 = a`, "
                + "`12 = b`, `03 = d`, and `13 = e`. The corresponding faces about edge `01` are `(0,1,2)` and `(0,1,3)`, "
                + "with vertex `3` omitted in the split Gram. The exact identity is "
                + "`(fullGram (faceGram3 x a b) ![-d,-e,-o] 1).det = -CFMPPhysicalCorner.gramMinus x o a b d e`. "
                + "It includes degenerate inputs.")),
            Paragraph(Text("Wenlin Zhang (AlyciaBHZ) reindexes `Fin 3 ⊕ Unit` to `Fin 4` by sending the face indices to `0,1,2` "
                + "and the `Unit` index to `3`. The face block, both off-diagonal blocks and the final diagonal entry then agree "
                + "entry by entry with the length Gram in vertex order. Simultaneous row and column reindexing preserves the determinant. "
                + "Expansion along row zero and normalization of the three-by-three minors give the negative of the polynomial owned by "
                + "`CFMPPhysicalCorner.gramMinus`. [Original proof](https://github.com/the-omega-institute/trureturing/blob/c3d5a856577b20fa248e50f95b0ec00572ba58d6/D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPSeamCollar.lean)")),
            Paragraph(Text("On the corrected 160-tetrahedron carrier, a directed face `(f,t)` with `f ∈ Fin 4` and `0 ≤ t < 160` "
                + "pairs with `(f,t′)` where `t′ = faceMove f t`. The pairing fixes each of the three surviving vertex labels. "
                + "For a common owner-length function `L`, write `S_t(i,j) = L(key(u,v,t))` for distinct vertices `i,j`, "
                + "where `(u,v)` is the increasing complementary pair `compPair i j`. The shared face uses the same three owner keys "
                + "on both cells. The literal tables give 640 directed occurrences, 320 involutive pairs and 1,920 matching directed "
                + "face-edge owner keys. [Physical face-role correction](https://github.com/the-omega-institute/trureturing/issues/39254#issuecomment-7471477115) "
                + "· [Literal carrier tables](https://github.com/the-omega-institute/trureturing/blob/aa021a542af60872baeb06e7a3c1691ece4cb830/D5/S3/Geometry/Hyperideal/CFMPConnectedMixedCapObstruction.lean)")),
            Paragraph(Text("Write the surviving labels in increasing order as `v₀,v₁,v₂` and set `v₃ = f`. With "
                + "`sᵢⱼ = S_t(vᵢ,vⱼ)` and `s′ᵢⱼ = S_t′(vᵢ,vⱼ)`, take the shared block `A = faceGram3 s₀₁ s₀₂ s₁₂`. "
                + "The source omitted column is `a = (−s₀₃, −s₁₃, −s₂₃)` and the target column is `b = (−s′₀₃, −s′₁₃, −s′₂₃)`. "
                + "Both omitted diagonal entries are `1`. The full blocks `fullGram A a 1` and `fullGram A b 1` are the two cell Grams "
                + "in this split order. Each uses its own lengths in the determinant identity, in the order `01,23,02,12,03,13`. "
                + "When all local coshes lie in `(1,3]`, `PhysicalGramCube.gram_cube_positive` gives both strict negative full determinants, "
                + "and `faceGram3_det_neg` gives the strict negative face determinant.")),
            Paragraph(Text("The simultaneous common-angle vector `L = Len x` is conditional on the separate draft. Its "
                + "`physical_corrected_zero_with_face_transport` gives `1 + 1/16384 < xᵢ < capR(rᵢ)` for every owner, "
                + "`17/16 < xᵢ` for degree-six owners, and corrected owner angle sums of `2π`. The owner bounds give local coshes "
                + "in `(1,3]`. The same vector gives the face-cut and radial identity on the plane of zero omitted coefficient. "
                + "The collar extends the pairing off that plane. [#41215 draft](https://github.com/the-omega-institute/trureturing/pull/41215) "
                + "· [Common-vector source](https://github.com/the-omega-institute/trureturing/blob/aa021a542af60872baeb06e7a3c1691ece4cb830/D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPPhysicalCarrierTransport.lean)")),
            Paragraph(Text("Apply `face_center_margin` on both sides and `open_metric_collar` at `((1,1,1),0)`, or at any common strict face point. "
                + "On the intersection of the source strict margin and the preimage of the target strict margin, both charts have positive "
                + "facial coefficients, negative support evaluations at all four vertices and negative Gram square. For positive normal squares "
                + "`q_source` and `q_target`, `across A a b r` with `r = √(q_source/q_target)` preserves the face projection and sends "
                + "the omitted coefficient `z` to `−rz`. It fixes the face pointwise, pairs source `z ≤ 0` with target `z′ ≥ 0`, and "
                + "preserves the mixed Gram and normalized radial pairing. The inverse on the image is `across A b a r⁻¹`, with both "
                + "compositions equal to the identity. Hyperbolic distance requires Lorentzian realizations and a common time sheet.")),
            Paragraph(Text("Zhang's written placement covers all 640 directed seams. The author reports exact replay on five rational "
                + "owner vectors with 16,000 mixed off-face Gram, inverse and strict-cut checks and 2,036 asymmetric normal-square cases. "
                + "The carrier tables independently reproduce the face incidence counts above. The original rational vectors and off-face "
                + "replay program and outputs remain unlocated. The full edge-link and vertex atlas, manifold gluing and general CFMP remain open. "
                + "[Original registration](https://github.com/the-omega-institute/trureturing/issues/39254#issuecomment-7510367337) "
                + "· [Author's replay report](https://github.com/the-omega-institute/trureturing/pull/41701)")))));
}
