using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.VertexAlgebra.StateField;

internal sealed class C48ProjectedCasimirRecurrenceDocument : IScribeDocumentDefinition
{
    private const string Source = "D5/S3/VertexAlgebra/StateField/C48ProjectedCasimirRecurrence.";

    private static DocumentBlock DescribeDeclaration(
        string selector, string title, string statement, DescribeRole role = DescribeRole.Theorem) =>
        Describe.Lean(
            DescribeId.Create("c48-projected-casimir-" + selector.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Source + selector), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(statement))), role);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Projected Casimir recurrence",
        H("Projected Casimir recurrence"),
        Blocks(
            DescribeDeclaration("physicalCasimir", "Physical Casimir",
                "For input weight h and physical weight n, sum the ordinary mode of index 2h−1−n of each embedded basis vector applied to its embedded dual vector.",
                DescribeRole.Definition),
            DescribeDeclaration("contraction", "Projected contraction",
                "Write Jⱼ for the projection under π₉ of the sum over the basis. The mode j of the insertion a acts on the embedded basis vector, and the resulting state acts in mode 2h−8−j on the embedded dual vector.",
                DescribeRole.Definition),
            DescribeDeclaration("projected_casimir_recurrence", "Odd-mode elimination at physical weight twelve",
                "Assume a symmetric nondegenerate complex bilinear form, a projection π₉ that kills translations, and vanishing projected readouts in modes 1 and 3 of a against the physical weight-eight and weight-ten Casimirs, respectively. Then J₀ + 2J₁ = 0 and J₁ + 3J₂ + 2J₃ = 0. The projected readout in mode 5 against the physical weight-twelve Casimir equals J₂ + 4J₃ + 5J₄ + 2J₅."),
            DescribeDeclaration("projected_weight_five_contraction", "Contractions for weight-five inputs",
                "At h = 5, assume the same symmetry, nondegeneracy, translation and lower readout conditions. For f in the projection codomain, assume the projected mode-5 and mode-7 readouts against the physical weight-twelve and weight-fourteen Casimirs are −(123563/150)f and −(255013/50)f, respectively. Also assume J₄ = −(489/50)f and J₅ = J₆ = J₇ = 0. Eliminating the mode-5 and mode-7 relations yields J₂ = −(25462/75)f, J₃ = −(2721/25)f, and −J₂ + (4/9)J₄ = (25136/75)f."))));
}
