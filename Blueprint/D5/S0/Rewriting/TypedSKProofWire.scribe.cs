using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Rewriting;

internal sealed class TypedSKProofWireDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/Rewriting/TypedSKProofWire";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Request binding for a typed SK proof certificate",
        H("Request binding for a typed SK proof certificate"),
        Blocks(
            Paragraph(Text("The outer pair carries a complete numerical request and a tagged "
                + "payload. Tag zero selects the positive branch. The payload contains the "
                + "annotated term, the proposed normal form, the checking fuel and the "
                + "evaluation fuel. Each term uses an empty-context syntax frame. The original "
                + "context comes from the request and supplies the meaning of every index.")),
            Describe.Lean(
                DescribeId.Create("exact-bound-proof"),
                DeclarationHandle.Create($"{Module}.decode_exact"),
                H("Recover all fields for the same request"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every ordered context, goal, number, annotated term "
                    + "and evidence, decoding the number for that request gives the term and "
                    + "evidence exactly when the number is their positive encoding for that "
                    + "request. Both fuel values and the normal form are preserved."))),
                DescribeRole.Theorem),
            Paragraph(Text("The decoder checks the request and the syntax of the evidence. "
                + "Acceptance still requires replay of both original programs.")))));
}
