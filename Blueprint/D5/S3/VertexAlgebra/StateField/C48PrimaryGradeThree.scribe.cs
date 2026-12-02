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
        "Virasoro modes on grade three at central charge 48",
        H("Virasoro modes on grade three at central charge 48"),
        Blocks(
            Paragraph(Text("Let F be a complex state-field vertex algebra with a grading G. Negative grades vanish, and the jth mode of a state of grade h takes grade d into grade h+d−j−1. The lower-grade data give the vacuum line in grade zero, the conformal line in grade two, and a symmetric complex bilinear form B whose values on the two generators paired with themselves are 1 and 24, respectively.")),
            DescribeDeclaration("VirasoroRelations", "Virasoro commutator",
                "Write L_m for mode m+1 of the conformal state. For every pair of integer indices m and n and every state, L_m L_n is L_n L_m plus (m−n)L_(m+n) and a scalar term. That term is 4(m³−m) times the state if m+n=0 and zero otherwise.",
                DescribeRole.Definition),
            DescribeDeclaration("mode_three_descendant", "Third mode of the vacuum descendant",
                "Under the Virasoro commutator at central charge 48, L₃L₋₃1 = 96·1. The commutator at indices 3 and −3 gives this scalar because L₃ and L₀ kill the vacuum.",
                DescribeRole.Theorem),
            DescribeDeclaration("mode_two_conformal", "Second Virasoro mode of the conformal state",
                "Under the central-charge-48 Virasoro relations, L₂ applied to the conformal state gives 24 times the vacuum. Use the commutator at indices 2 and −2 on the vacuum.",
                DescribeRole.Theorem),
            DescribeDeclaration("primary", "Vacuum coordinate kernel",
                "The submodule P₃ of grade three is the kernel of the linear functional x ↦ B(1,L₃x)/96.",
                DescribeRole.Definition),
            DescribeDeclaration("mem_primary_iff", "Joint kernel of positive Virasoro modes",
                "Assume the Virasoro commutator, the lower-grade data, and that grade one vanishes. A state in grade three belongs to P₃ exactly when L_m kills it for every positive integer m. The vacuum pairing detects L₃ because its image is in the vacuum line. On grade three, L₂ and all L_m with m > 3 vanish by the grading. For x in P₃, the commutator then gives L₂L₁x = L₃x = 0. Since L₁x lies in the conformal line and L₂ sends its generator to 24 times the vacuum, L₁x = 0.",
                DescribeRole.Theorem),
            DescribeDeclaration("split", "Kernel and vacuum descendant coordinates",
                "Under the Virasoro commutator and the lower-grade data, the complex linear equivalence from P₃ × ℂ onto grade three sends (p,a) to p+aL₋₃1. The vacuum coordinate takes value 1 on L₋₃1 since L₃L₋₃1=96·1. The inverse reads the vacuum coordinate and subtracts that multiple of L₋₃1. When grade one vanishes, P₃ is the joint kernel of the positive Virasoro modes on grade three.",
                DescribeRole.Definition),
            DescribeDeclaration("finrank_primary", "Dimension from the character",
                "Assume the Virasoro commutator, the lower-grade data, vanishing grade one, and finite-dimensional nonnegative grades. Assume a weight-24 modular form for the full modular group has period-one expansion equal to the square of the shifted discriminant expansion times the series of actual grade dimensions. The lower-grade dimensions are 1, 0, and 1. The character theorem gives dimension 42,987,520 in grade three. The linear equivalence then gives dimension 42,987,519 for P₃.",
                DescribeRole.Theorem))));
}
