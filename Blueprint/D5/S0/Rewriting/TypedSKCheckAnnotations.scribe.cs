using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Rewriting;

internal sealed class TypedSKCheckAnnotationsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/Rewriting/TypedSKCheckAnnotations";

    private static DocumentBlock Result(string declaration, string title, string text) =>
        Describe.Lean(
            DescribeId.Create("typed-sk-" + declaration.Replace('_', '-')),
            DeclarationHandle.Create($"{Module}.{declaration}"), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(text))), DescribeRole.Theorem);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The original annotation routes copy the annotated types and form the internal K and S types.",
        H("Constructing annotated K and S types"),
        Blocks(
            Result("k_walk", "K annotations",
                "The successful K route leaves the internal prefix of its result type above the unchanged type stack, within the K bound."),
            Result("s_walk", "S annotations",
                "The successful S route leaves the internal prefix of its result type above the unchanged type stack, within the S bound."))));
}
