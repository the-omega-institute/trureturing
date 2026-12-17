using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Information.GramGeometry;

internal sealed class RealFiveByFiveFourthEigenvalueRigidityDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The fifth eigenvalue of a real five-by-five product-bounded Gram under a fourth-eigenvalue guard.",
        H("Fourth-eigenvalue rigidity under a unit product cap"),
        Blocks(Describe.Lean(
            DescribeId.Create("real-five-by-five-fourth-eigenvalue-rigidity"),
            DeclarationHandle.Create(
                "D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveFourthEigenvalueRigidity.raw_product_bounded_five_by_five_fifth_eigenvalue_le_two_of_fourth_ge_four"),
            H("A fourth eigenvalue of at least four forces the fifth eigenvalue to be at most two"),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Let B be a real positive semidefinite Gram indexed by ordered pairs in Fin 5 × Fin 5. " +
                    "For every pair of real five-component vectors x and y, the quadratic form of B on " +
                    "their product vector is at most the product of their squared Euclidean norms. " +
                    "Order the raw eigenvalues of B in nonincreasing order, with multiplicities and zeros, " +
                    "starting at λ₀. If λ₃ ≥ 4, then λ₄ ≤ 2.")),
                Paragraph(Text(
                    "The first five ordered eigenmodes give a contractive real matrix pencil. The fourth-eigenvalue " +
                    "guard gives squared Frobenius energy at least four on the unit sphere of its first four coefficient " +
                    "directions. The odd determinant argument finds a singular unit slice in those directions. Its " +
                    "four nonzero singular values equal one by the contraction and energy bounds. One fixed pair of " +
                    "orthogonal changes of coordinates puts this reference slice in the form diag(I₄, 0).")),
                Paragraph(Text(
                    "The last coefficient, orthogonality to the reference, and the scalar matrix corner impose three " +
                    "linear constraints on five coefficient directions. Their common kernel contains a two-plane. " +
                    "On its unit circle, the Schur limit gives a positive semidefinite defect whose trace is zero " +
                    "by the energy bound and the zero corner. Saturation of the left and right contractions gives " +
                    "two border annihilations. The bordered Pfaffian identity applied to the whole plane forces " +
                    "both linear border maps to vanish.")),
                Paragraph(Text(
                    "The reference slice and an orthonormal basis of the two-plane yield I₄ and two anticommuting " +
                    "skew isometries J and K. All retained blocks lie in the span of I₄, J, K, and JK. The retained " +
                    "block map from five coefficient directions therefore has a unit kernel vector. On that vector, " +
                    "the left and right contraction bounds each control one squared border norm together with the " +
                    "squared scalar corner. The squared Frobenius energy is at most two. The fifth ordered " +
                    "eigenvalue of the original Gram lower-bounds the energy on every unit coefficient vector."))),
            DescribeRole.Theorem))));
}
