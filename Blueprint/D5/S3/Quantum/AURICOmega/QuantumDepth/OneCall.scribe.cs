using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.QuantumDepth;

internal sealed class OneCallDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/AURICOmega/QuantumDepth/OneCall";

    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/QuantumGeometry/loning2026quantumdepthquery");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "One quantum query to a uniform bilateral word.", H("One quantum query to a uniform bilateral word"), Blocks(
            Describe.Lean(DescribeId.Create("hurwitz-quantum-one-call-coset-twirl"),
                DeclarationHandle.Create(Owner + ".cosetAction_eq"),
                H("Every residue pair gives the complete depolarizing channel"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The sixteen possible bilateral matrices at fixed residues send the four-level signal to its maximally mixed state. The reference retains its original marginal."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("hurwitz-quantum-one-call-uniform-depth"),
                DeclarationHandle.Create(Owner + ".physical_positive_depth_one_call"),
                H("A uniform word at any positive depth gives the same channel"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("This average uses the exact independent endpoint laws for the two sides. Its entries are the partial trace of the input divided by four, on the signal diagonal."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("hurwitz-quantum-one-call-blindness"),
                DeclarationHandle.Create(Owner + ".one_call_success"),
                H("A single query has equal-prior success one half"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The two choices of positive depth induce the same output even on a joint state with an arbitrary reference. Consequently any measurement of that output succeeds with probability one half under equal priors. [Source argument](https://github.com/the-omega-institute/trureturing-experiments/blob/448cc098bee4cd2d0d6b2b617d548f8f70d6e5c1/experiments/ch39-omega-research/replay/route-readout-certificates/query-notes/quantum-depth-query.md)."))),
                DescribeRole.Theorem))));
}
