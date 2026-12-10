using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Walks.VirenP8;

internal sealed class SupportDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Walks/VirenP8/Support";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Observer/viren2026uniformaveragemixing");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A positive probability law on at most sixteen distinct positive times gives uniform average mixing on the eight-vertex path.",
        H("Sixteen times suffice for uniform average mixing on the eight-vertex path"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("viren-p8-support"),
                DeclarationHandle.Create(Module + ".result"),
                H("A positive law with at most sixteen support times"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "The vertices are numbered zero through seven, with an edge between consecutive vertices. "
                            + "The entries being averaged are the squared complex moduli of the exponential of time times the imaginary unit times the adjacency matrix. "
                            + "The law has a nonempty set of distinct positive real times and positive weights summing to one. "
                            + "Every entry of the averaged matrix equals one eighth.")),
                    Paragraph(Text(
                        "A diagonal change of phase relates the complex walk to the exponential of a real skew-symmetric path generator. "
                            + "Transposition and path reversal give sixteen off-diagonal representatives. "
                            + "The row sums then determine the diagonal. "
                            + "The sample matrix has these sixteen coordinates and a constant normalization row.")),
                    Paragraph(Text(
                        "The Appendix A times supply the columns of the exact sample matrix. "
                            + "Integer checks bound the error of a degree-twelve Taylor sum followed by eight rounded squarings. "
                            + "A preconditioned residual below one fortieth proves invertibility. "
                            + "The solution differs from the approximate weights by less than one two-hundred-fiftieth in the supremum norm, which proves positivity.")),
                    Paragraph(Text(
                        "Move the first sample through the interval from 0.77 to 2.14 and express the moving column in the original sample basis. "
                            + "The minimum of the continuous boundary functions is positive at one end and negative at the other. "
                            + "At a zero of this minimum, the moving column and the retained columns still give the same weighted coordinates, with one weight zero. "
                            + "Discard zero weights and sum the weights of indices with equal times. "
                            + "The minimum support size remains open."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("viren-2026-p8-fewer-than-seventeen-times"),
                    ResolutionKind.Proved)))));
}
