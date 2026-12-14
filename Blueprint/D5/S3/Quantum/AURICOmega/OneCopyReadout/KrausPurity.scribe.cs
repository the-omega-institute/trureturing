using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.OneCopyReadout;

internal sealed class KrausPurityDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/OneCopyReadout/KrausPurity.";
    private static readonly LibraryNoteRef Manuscript =
        LibraryNoteRef.Create("D5/L/HilbertOperators/auriclexa2026onecopyreadout");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Continuation of normalized squared-entry identities",
        H("Continuation of normalized squared-entry identities"),
        Blocks(
            Result("purity-on-hermitian-matrices", "cross_readout_from_density", "The cleared squared-entry identity extends to Hermitian inputs", "Clear both purity denominators. Homogeneity gives the identity on positive matrices, and polynomial continuation along positive translates gives the identity on every Hermitian matrix."),
            Result("uniform-purity", "uniform_purity_from_nonconstant_slot", "A changing slot forces uniform purity scaling", "Restrict to a plane on which the classical slot reading varies. Its squared-entry polynomial is independent of the input purity polynomial. The polynomial identity forces the output purity to be proportional to the input purity."),
            Result("gram-saturation", "entry_phases_of_gram", "The Gram diagonal and one reference column determine the phases", "The manuscript reaches the classification through a rank-one Choi matrix. This Lean proof uses a different intermediate statement. The common Gram diagonal fixes the norms. When the reference is zero, all columns vanish and every phase can be one. For a nonzero reference, the reference column saturates the Cauchy–Schwarz inequality. Mathlib’s norm_inner_eq_norm_iff gives proportionality to the nonzero reference vector. Equality of norms gives unit phases."))));

    private static DocumentBlock Result(string id, string declaration, string title, string content) =>
        Describe.Lean(
            DescribeId.Create(id),
            DeclarationHandle.Create(Module + declaration),
            H(title),
            StatementSource.WithoutFormula(),
            declaration == "entry_phases_of_gram" ? AssessedProvenance.FromRepo() : AssessedProvenance.FromLiterature(Manuscript),
            Blocks(Paragraph(Text(content))),
            DescribeRole.Theorem);
}
