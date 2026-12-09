using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.VertexAlgebra.TwistedGround.FiniteMode;

internal sealed class TwoRadiusFloorDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Sharp Two-Radius Heat Extraction",
        H("Sharp Two-Radius Heat Extraction"),
        Blocks(
            Describe.Lean(DescribeId.Create("two-radius-coeff"),
                DeclarationHandle.Create("D5/S3/VertexAlgebra/TwistedGround/FiniteMode/TwoRadiusFloor.twoRadius_coeff"),
                H("Exact diagonal coefficient"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At level n the radial coefficient is ((aq)^n − q a^n)/(1−q), multiplied by the common unit-modulus collar character at that level."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("two-radius-comp-shell-zero"),
                DeclarationHandle.Create("D5/S3/VertexAlgebra/TwistedGround/FiniteMode/TwoRadiusFloor.twoRadius_comp_shell_zero"),
                H("Exact preservation of the ground"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The normalized difference of the two diagonal heat collars is the identity on the ground projection. The proof uses the exact complex coefficient action on the full Hilbert space."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("two-radius-comp-shell-one"),
                DeclarationHandle.Create("D5/S3/VertexAlgebra/TwistedGround/FiniteMode/TwoRadiusFloor.twoRadius_comp_shell_one"),
                H("Exact cancellation of level one"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At level one the factors aq and qa cancel before rescaling. All basis multiplicities in that shell are included."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("two-radius-floor"),
                DeclarationHandle.Create("D5/S3/VertexAlgebra/TwistedGround/FiniteMode/TwoRadiusFloor.twoRadius_floor"),
                H("Uniform tail error"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Fix decay factors 0 ≤ a ≤ 1 and 0 < q < 1. If a(1+q) ≤ 1, the operator-norm distance from the ground projection is at most qa². The absolute multiplier on energy n ≥ 2 is qaⁿ times the finite geometric sum from zero through n − 2. The successive terms are nonincreasing under the stated radius condition. The result allows infinite or repeated Hilbert-basis labels."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("two-radius-floor-eq-of-level-two"),
                DeclarationHandle.Create("D5/S3/VertexAlgebra/TwistedGround/FiniteMode/TwoRadiusFloor.twoRadius_floor_eq_of_level_two"),
                H("Attainment at an occupied level two"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("If some Hilbert-basis vector has level two, evaluating the error on that unit vector attains qa². In the intended opposite-flux Q134 comparison set a = exp(−u) and q = exp(−δ) for the shifted complementary generator Hₒ − 4/3. The physical application requires the original sector identification and phase-bearing same-source readings with H30 opposite/right, K23 ordinary/left, and the full spectator. The stress extraction retains the order exp(−tHₚ) C₂ C₄ Aext s."))), DescribeRole.Theorem))));
}
