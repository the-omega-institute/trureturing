using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Measurement;

internal sealed class OneWaySchurPhaseDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Measurement/OneWaySchurPhase.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Which two-path Schur channels admit one-way implementation?",
        H("A classical message for a two-path receiver"),
        Blocks(
            Node("joint", "Joint", "Joint matrix", "Group the path basis by Bob's first or second path. Each receiver block has one row and column per Alice path.", DescribeRole.Definition),
            Node("marginal", "aliceMarginal", "Alice's observable marginal", "Trace out Bob by adding the two receiver-diagonal blocks.", DescribeRole.Definition),
            Node("semicausal", "Semicausal", "Independence from Bob's input", "For any two input matrices with equal Alice marginals, the outputs of entrywise multiplication by the symbol must also have equal Alice marginals.", DescribeRole.Definition),
            Node("protocol", "Protocol", "An instrument and a classical message", "Alice applies a diagonal instrument. She sends the message index and discards a private Kraus index. The squared amplitudes sum to one for every Alice path. Bob assigns a unit phase to the message.", DescribeRole.Definition),
            Node("kraus", "kraus", "Local Kraus factors", "In the first receiver block multiply Alice's diagonal amplitude by the reported phase. In the second block use Alice's amplitude alone.", DescribeRole.Definition),
            Node("apply", "apply", "Unconditional output", "Sum the Kraus conjugations over both the reported messages and the discarded local outcomes.", DescribeRole.Definition),
            Node("result", "one_way_iff_semicausal", "Finite exact implementation", "For a positive unit-diagonal symbol, independence from Bob's input holds exactly when one such protocol realizes the entire channel. Its number of message values is at most twice the number of Alice paths. Equal diagonal blocks give two Gram factors related by a unitary. The unitary's finite spectrum gives phases and positive weights. Factoring each weight gives Alice's individual Kraus amplitudes. The converse follows because summing the diagonal receiver blocks cancels every feedback phase.", DescribeRole.Theorem))));

    private static DocumentBlock Node(string id, string name, string title, string explanation, DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(explanation))), role);
}
