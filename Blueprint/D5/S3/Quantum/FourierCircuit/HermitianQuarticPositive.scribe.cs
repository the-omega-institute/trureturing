using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.FourierCircuit;

internal sealed class HermitianQuarticPositiveDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact four-dimensional Hermitian positivity from the shifted determinant",
        H("Exact four-dimensional Hermitian positivity from the shifted determinant"), Blocks(
            Describe.Lean(DescribeId.Create("hermitian-quartic-positivity"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/HermitianQuarticPositive.positive_iff_quartic_coefficients"),
                H("A literal four-dimensional operator is PSD exactly when its real shifted determinant has nonnegative coefficients"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The theorem consumes the determinant of the original Hermitian operator rather than a supplied eigenvalue factorization. The real factors follow by evaluating its characteristic polynomial at the negative shift; dimension four cancels the sign. Nonnegative spectral values give nonnegative elementary symmetric coefficients, and a negative spectral value would create a positive root that the coefficient conditions exclude. This separates operator positivity from any Pauli-axis or eigenframe selection, and does not settle unrestricted dimension-six mutually unbiased bases."))), DescribeRole.Theorem),
            Paragraph(Text("Wenlin Zhang (AlyciaBHZ) derived the ordered Pauli cofactor square, signed determinant and scalar tests. " +
                "[Original submission](https://github.com/the-omega-institute/trureturing/pull/41731), " +
                "[original registration](https://github.com/the-omega-institute/trureturing/issues/39201#issuecomment-7512623236), " +
                "[Registered recovery](https://github.com/the-omega-institute/trureturing/issues/39201#issuecomment-7862922526), " +
                "[original Lean proof](https://github.com/the-omega-institute/trureturing/blob/1d1175d974004098d1d2b885b1303f08b9bb4bdb/D5/S3/Quantum/FourierCircuit/PauliCofactor.lean) and " +
                "[original Scribe](https://github.com/the-omega-institute/trureturing/blob/1d1175d974004098d1d2b885b1303f08b9bb4bdb/Blueprint/D5/S3/Quantum/FourierCircuit/PauliCofactor.scribe.cs). " +
                "[Hermitian spectral adapter](https://github.com/the-omega-institute/trureturing/pull/41790).")),
            Paragraph(Text("Let C be an arbitrary real 3-by-3 matrix and write P(C) = Σₐᵦ Cₐᵦ σₐ⊗σᵦ on ℂ⁴. " +
                "Use axes X, Y, Z in that order, with Y = iXZ and off-diagonal entries −i and i. " +
                "The tensor coordinates are (00,01,10,11), with row index a acting on the first site and column index b on the second. " +
                "Let cof(C)ₐᵦ be (−1)ᵃ⁺ᵇ times the minor obtained by deleting row a and column b, so cof(C) = adj(C)ᵀ. " +
                "Write s = Σₐᵦ Cₐᵦ², k = Σₐᵦ cof(C)ₐᵦ² and d = det C.")),
            Paragraph(Text("The literal operator satisfies P(C)² = sI−2P(cof(C)). Expand the product of the two finite sums " +
                "using Kronecker multiplication and the ordered Pauli multiplication table. Equal axes at both sites give sI. " +
                "For a pair of terms with unequal axes at one site only, reversing the pair changes one phase sign, so the terms cancel. " +
                "When the axes differ at both sites, each ordered product contributes the product of its two ±i phases. " +
                "The two reverse orders contribute equally. For fixed distinct rows a,c and columns b,e, the choices " +
                "(a,b),(c,e) and (a,e),(c,b) have opposite phase products. Collecting them gives the signed minor " +
                "at the complementary row and column, with coefficient −2. " +
                "[Ordered Pauli multiplication](https://github.com/the-omega-institute/trureturing/blob/f5ba12c837c04cbb133ac0300a6c2a3685010d5f/D5/S3/Quantum/Measurement/StabilizerPovmMaximalEntanglementRefutation.lean).")),
            Paragraph(Text("For any real shift t put Aₜ = tI+P(C). Its entry at zero-based indices r,q is " +
                "tδᵣq + Σₐᵦ Cₐᵦ σₐ[⌊r/2⌋,⌊q/2⌋] σᵦ[r mod 2,q mod 2]. " +
                "Write the rows of C as (a,b,c), (u,e,f), (g,h,j). The first row of Aₜ is " +
                "(t+j, g−ih, c−if, a−e−i(b+u)). Expand along that row by multiplying each entry in column q by " +
                "(−1)ᵠ and the determinant on the remaining rows and columns. Expand each of the four 3-by-3 minors " +
                "into six signed products. In decreasing powers t⁴, t³, t², t¹, t⁰, collecting those products gives " +
                "coefficients 1, 0, −2s, −8d, s²−4k, with imaginary part zero. This is the actual complex determinant " +
                "of Aₜ, computed by Matrix.det_succ_row_zero and Matrix.det_fin_three. " +
                "[Literal minor calculation](https://github.com/the-omega-institute/trureturing/blob/1d1175d974004098d1d2b885b1303f08b9bb4bdb/D5/S3/Quantum/FourierCircuit/PauliCofactor.lean#L85).")),
            Paragraph(Text("Set t = x+2. For every real x, the determinant of (x+2)I+P(C) is the real polynomial " +
                "F(x) = x⁴+8x³+(24−2s)x²+(32−8s−8d)x+((4−s)²−4k−16d) cast to ℂ. " +
                "Let G(C) require all three coefficients of x², x and the constant term to be nonnegative. " +
                "For x>0, G(C) implies that the determinant is nonzero since x⁴>0 and all other terms are nonnegative. " +
                "If d=0, G(C) holds exactly when s≤4 and 4k≤(4−s)². The linear coefficient gives s≤4, which implies " +
                "the quadratic inequality, and the constant coefficient gives the remaining bound. This covers every rank at most two.")),
            Paragraph(Text("For any four real numbers eⱼ with F(x) = ∏ⱼ(x+eⱼ) for every real x, G(C) holds exactly " +
                "when every eⱼ is nonnegative. A negative eⱼ gives the positive root −eⱼ, excluded by strict positivity. " +
                "Conversely, the coefficients of x², x and the constant term are the pair sum, triple sum and product " +
                "of the four eⱼ, so nonnegative eⱼ give G(C). For the actual operator M = 2I+P(C), each Pauli tensor " +
                "is Hermitian and its coefficient is real. Thus M is Hermitian, and the literal determinant formula " +
                "holds for every real x. Applying the Hermitian theorem above, with cubic coefficient 8, gives " +
                "M positive semidefinite exactly when G(C) holds.")),
            Paragraph(Text("For C with rows (1,1,0), (0,1,0), (0,0,1), the cofactor rows are " +
                "(1,0,0), (−1,1,0), (0,0,1). At zero-based entry (1,2), P(C)² is −4−2i, while " +
                "using adj(C) in the right-hand side gives −4+2i. For C = diag(1,1,1), the lower coefficients " +
                "of F are (18,0,−27) and F(x)=(x−1)(x+3)³, giving spectrum (−1,3,3,3) for M. " +
                "For C = diag(1,1,−1), the coefficients are (18,16,5) and F(x)=(x+5)(x+1)³, giving " +
                "(5,1,1,1). Both matrices C have singular values (1,1,1) and opposite signs of d. " +
                "The signed determinant terms distinguish the two positivity outcomes.")),
            Paragraph(Text("The four-pair normalized complement identity gives 6Q=2I+T for the actual spinor tensor. " +
                "The all-rank application still requires identifying that T with P(C) for the same normalized spinor " +
                "data in the matched coordinates and transporting positive semidefiniteness under the reindexing " +
                "and positive scale. The joint partial-transpose condition and unrestricted MUB6 remain open. " +
                "[Literal normalized complement and two-mode criterion](https://github.com/the-omega-institute/trureturing/blob/f5ba12c837c04cbb133ac0300a6c2a3685010d5f/D5/S3/Quantum/FourierCircuit/LiteralSectorBellCap.lean#L326-L342) and " +
                "[related physical scope](https://github.com/the-omega-institute/trureturing/issues/39201#issuecomment-7516543233).")))));
}
