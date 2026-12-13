using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.OneCopyReadout;

internal sealed class KrausDichotomyDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/OneCopyReadout/KrausDichotomy.";
    private static readonly LibraryNoteRef Manuscript =
        LibraryNoteRef.Create("D5/L/HilbertOperators/auriclexa2026onecopyreadout");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Finite Kraus branches for squared-entry readings",
        H("Finite Kraus branches for squared-entry readings"),
        Blocks(
            Result("scaled-monomial-branch", "scaled_unitary_from_uniform_purity", "Purity scaling and the exact successful diagonal readout give scaled monomial conjugation", "The diagonal quadratic identities force permutation support. Saturation of the Kraus Gram then makes the operators scalar multiples of the same monomial unitary."),
            Result("fixed-density", "fixed_state_on_density_inputs", "Constant normalized readings give one output state", "Adjust the input mixing weights by inverse success probabilities. The resulting convex family of normalized outputs has constant purity and hence consists of one density."),
            Result("canonical-branch-classification", "completely_positive_readout_dichotomy", "A canonical CP map with exact successful readout has one of two actions", "The finite Kraus representation supplies the matrix action on each input. The output is scaled monomial conjugation or fixed-state preparation with probability given by an effect."))));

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
