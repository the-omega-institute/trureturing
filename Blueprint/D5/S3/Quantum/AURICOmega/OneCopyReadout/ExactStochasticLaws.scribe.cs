using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.OneCopyReadout;

internal sealed class ExactStochasticLawsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/OneCopyReadout/ExactStochasticLaws.";
    private static readonly LibraryNoteRef Manuscript =
        LibraryNoteRef.Create("D5/L/QuantumGeometry/auriclexa2026onecopyreadout");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact stochastic laws on one input copy",
        H("Exact stochastic laws on one input copy"),
        Blocks(
            Result("one-copy-stochastic-laws", "exact_stochastic_laws", "Classify the success action and its stochastic columns", "Let I be any finite nonempty index set, including dimension one, and let K be column-stochastic on ordered pairs. Let Φ be a completely positive complex-linear map from I-by-I matrices to the same matrix space. For every positive semidefinite trace-one X the success trace of Φ(X) lies in (0,1], and K sends the weights |X_ab|² / Tr(X²) to |Φ(X)_ij|² / Tr(Φ(X)²). These conditions hold exactly under one or both of the following descriptions. In dimension one the descriptions coincide. A scaled monomial action Φ(X)=α U X U† has 0<α≤1. After relabeling only the output rows by the monomial permutation on both coordinates, each diagonal column is the corresponding basis column. For a≠b, only rows (a,b),(b,a) occur in those two input columns. Their block has diagonal t and off-diagonal 1−t with 0≤t≤1. A fixed-state action Φ(X)=Tr(EX)τ has 0<E≤I and τ positive semidefinite with trace one. Its diagonal columns equal w(τ), and the two columns at (a,b),(b,a) sum to 2w(τ), with w(τ)_ij=|τ_ij|²/Tr(τ²)."),
            Result("fixed-output-realization", "fixed_preparation_exists", "Realize fixed-state preparation by a CP map", "Its Choi matrix is the Kronecker product of the output density with the transposed positive effect."))));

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
