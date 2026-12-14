using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.FiniteCopyReadout;

internal sealed class FiniteCopyCyclicChildDimensionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/FiniteCopyReadout/CyclicChildDimension.";
    private static readonly LibraryNoteRef Manuscript =
        LibraryNoteRef.Create("D5/L/HilbertOperators/auriclexa2026finitecopyreadout");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The exact retained child dimension for distinct cyclic shifts",
        H("The exact retained child dimension for distinct cyclic shifts"),
        Blocks(
            Result("cyclic-child-dimension-lower", "cyclic_probes_force_child_bound", "The finite probe set forces one child level per shift", "Use a basis ray and the specified flat phase rays. Distinct translations of the reference label supply the required independent rows at the basis input."),
            Result("cyclic-child-dimension-attainment", "cyclic_child_bound_attained", "One child level per shift suffices", "Use the orthogonal shift labels and select the first marginal when additional copies are available."))));

    private static DocumentBlock Result(string id, string declaration, string title, string content) =>
        Describe.Lean(
            DescribeId.Create(id),
            DeclarationHandle.Create(Module + declaration),
            H(title),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromLiterature(Manuscript),
            Blocks(Paragraph(Text(content))),
            DescribeRole.Theorem);
}
