using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.PartizanGame;

internal sealed class Octal072031Document : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/Combinatorics/liang2026partizanoctal");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Even heaps in the normal-play partizan octal game 0.72:0.31.",
        H("Even Heaps in 0.72:0.31"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("liang-octal-even-heaps"),
                DeclarationHandle.Create("D5/S3/Combinatorics/PartizanGame/Octal072031.heap_even"),
                H("Liang's even-heap formula"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Let G(n) be the short-game value of a single heap of size n, let star be {0 | 0}, " +
                        "and let up be {0 | star}. The even-heap formula stated in Section 6.3 for 0.72:0.31 " +
                        "is G(2) = -up, G(4) = 0, and G(2m) = (2m - 4) up for every integer m at least 3. " +
                        "The multiple denotes a disjunctive sum, and the equalities are in Conway's game order.")),
                    Paragraph(Text(
                        "For heaps of size at least three, Right's only option is the heap one token smaller. " +
                        "Left can leave a heap one or two tokens smaller, or remove one token and split the " +
                        "remainder into two nonempty heaps. Each split option has the sum of the two heap values. " +
                        "The whole-heap moves at sizes one and two enter the initial values, and direct " +
                        "game comparisons give the values through size five.")),
                    Paragraph(Text(
                        "Use strong induction on the heap size, including odd heaps because split moves reach them. " +
                        "For size n at least four, the proposed value has n minus four copies of up, with an extra " +
                        "star at odd sizes. Two stars cancel. Bound the contributions of the three smallest heaps " +
                        "separately, using the strict upper bound up plus star for the heap of size three.")),
                    Paragraph(Text(
                        "At even sizes at least six, every split is bounded by the sum of the heap two tokens " +
                        "smaller and a star. The split with a singleton attains this bound. At odd sizes at least " +
                        "seven, every split is bounded by the proposed multiple of up with its star omitted. " +
                        "Use these two bounds and the neighboring heap values in the two recursive Conway " +
                        "inequalities. The even comparison uses the attaining split, and the odd comparison " +
                        "uses the left option at the proposed multiple of up. Together the comparisons close " +
                        "the induction."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("liang-partizan-octal-even-heaps"), ResolutionKind.Proved))
        ), []));
}
