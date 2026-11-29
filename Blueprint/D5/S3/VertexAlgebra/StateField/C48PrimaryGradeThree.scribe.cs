using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.VertexAlgebra.StateField;

internal sealed class C48PrimaryGradeThreeDocument : IScribeDocumentDefinition
{
    private const string Source = "D5/S3/VertexAlgebra/StateField/C48PrimaryGradeThree.";

    private static DocumentBlock DescribeDeclaration(
        string selector, string title, string statement, DescribeRole role) =>
        Describe.Lean(DescribeId.Create("c48-primary-grade-three-" + selector.ToLowerInvariant().Replace('_', '-')),
            DeclarationHandle.Create(Source + selector), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(statement))), role);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Grade-three primaries at central charge 48",
        H("Grade-three primaries at central charge 48"),
        Blocks(
            Paragraph(Text("Let F be a complex state-field vertex algebra with a grading G. Negative grades vanish, and the jth mode of a state of grade h takes grade d into grade h+d−j−1. The lower-grade data give the vacuum line in grade zero, the conformal line in grade two, and a symmetric complex bilinear form B whose values on the two generators paired with themselves are 1 and 24, respectively.")),
            DescribeDeclaration("VirasoroRelations", "Virasoro commutator",
                "Write L_m for mode m+1 of the conformal state. For every pair of integer indices m and n and every state, L_m L_n is L_n L_m plus (m−n)L_(m+n) and a scalar term. That term is 4(m³−m) times the state if m+n=0 and zero otherwise.",
                DescribeRole.Definition),
            DescribeDeclaration("primary", "Vacuum coordinate kernel",
                "The submodule P₃ of grade three is the kernel of the linear functional x ↦ B(1,L₃x)/96.",
                DescribeRole.Definition),
            DescribeDeclaration("mem_primary_iff", "Characterization by positive modes",
                "Assume the Virasoro commutator, the lower-grade data, and that grade one vanishes. A state in grade three belongs to P₃ exactly when L_m kills it for every positive integer m. The vacuum pairing detects L₃ because its image is in grade zero. The grading forces L₂ and all modes above L₃ to vanish. The commutator of L₂ and L₁ then forces L₁ to vanish because L₁ lands in the conformal line and L₂ sends its generator to 24 times the vacuum.",
                DescribeRole.Theorem),
            DescribeDeclaration("split", "Primary and vacuum descendant coordinates",
                "Under the Virasoro commutator and the lower-grade data, the complex linear equivalence from P₃ × ℂ onto grade three sends (p,a) to p+aL₋₃1. The vacuum coordinate takes value 1 on L₋₃1 since L₃L₋₃1=96·1. The inverse reads the vacuum coordinate and subtracts that multiple of L₋₃1. When grade one vanishes, the characterization identifies P₃ with the highest-weight primaries.",
                DescribeRole.Definition),
            DescribeDeclaration("finrank_primary", "Dimension from the character",
                "Assume the Virasoro commutator, the lower-grade data, vanishing grade one, and finite-dimensional nonnegative grades. Assume a weight-24 modular form for the full modular group has period-one expansion equal to the square of the shifted discriminant expansion times the series of actual grade dimensions. The lower-grade dimensions are 1, 0, and 1. The character theorem gives dimension 42,987,520 in grade three. The linear equivalence then gives dimension 42,987,519 for P₃.",
                DescribeRole.Theorem))));
}
