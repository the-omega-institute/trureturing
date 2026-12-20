using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.Measures.AdjointCantorvalDistance;

internal sealed class ContinuityDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Topology/Measures/AdjointCantorvalDistance/Continuity.";
    private static readonly LibraryNoteRef Paper =
        LibraryNoteRef.Create("D5/L/Analysis/jastrzebski2026center");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Hausdorff transport for geometric distance centers.",
        H("Continuity of geometric distance centers"),
        Blocks(
            Paragraph(Text("Jastrzębski and Marchwicki use the Hausdorff metric on nonempty compact sets in §8.5. Theorem 8.12(a) proves upper semicontinuity for the whole family. Part (b) gives continuity at trivial centers, and parts (c)–(d) classify the middle interval. Problem 10.4 asks for the remaining range. The paper cites Bartoszewicz, Filipczak, Horbaczewska, Lindner and Prus-Wiśniowski, Theorem 3.7, on discontinuity at nontrivial centers in the space of all compact sets. The geometric family has its own continuity points."
                + " https://arxiv.org/html/2612.09143v1#S8.Thmtheorem12"
                + " https://arxiv.org/html/2612.09143v1#S10.Thmtheorem4"
                + " https://doi.org/10.12775/tmna.2023.023")),
            Describe.Lean(DescribeId.Create("missing-compact-lipschitz"),
                DeclarationHandle.Create(Owner + "missingCompact_lipschitz"),
                H("Hausdorff Lipschitz estimate for the compact missing sums"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Paper),
                Blocks(Paragraph(Text("For 0 < p,q ≤ 1/3 the Hausdorff distance between the missing odd-gap sums is at most (9/4)|p−q|. The recursion is Lemma 8.3 in the paper's even-gap units, with K(q)=qM_q. Compactness attains nearest points. Match the same affine branch or match points of the connecting interval by clamping to its new endpoints. The resulting two-sided estimate is H ≤ H/9 + 2|p−q|, where H is the original Hausdorff distance."
                    + " https://arxiv.org/html/2612.09143v1#S8.Thmtheorem3"))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("normalized-quarter-lipschitz"),
                DeclarationHandle.Create(Owner + "normalized_quarter_lipschitz"),
                H("Hausdorff Lipschitz estimate through one quarter"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Paper),
                Blocks(Paragraph(Text("For 0 < p,q ≤ 1/4, the normalized distance centers are within 5|p−q| in the Hausdorff metric. The quarter-range formula matches zero, each discrete index and its limit q, the interval [q,1/2−q], and the translated and dilated compact missing sums. Every scale power is uniformly Lipschitz on this range, so the bound is independent of the scale index."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("literal-continuous-at-iff"),
                DeclarationHandle.Create(Owner + "literal_continuousAt_iff"),
                H("Continuity in literal and normalized units"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Paper),
                Blocks(Paragraph(Text("For every 0 < q < 1/2, the literal and normalized center maps are continuous at the same parameters. Fact 2.1 scales distances by q/(1−q), the hull length of the one-based series. Multiplication by a continuous scalar acts continuously on nonempty compact sets, and the reciprocal is continuous on the same parameter domain."
                    + " https://arxiv.org/html/2612.09143v1#S2.Thmtheorem1"))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("continuous-at-of-lt-quarter-or-high"),
                DeclarationHandle.Create(Owner + "continuousAt_of_lt_quarter_or_high"),
                H("Continuity inside the quarter and high ranges"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Paper),
                Blocks(Paragraph(Text("Both center maps are Hausdorff continuous at q if 0 < q < 1/4 or 47/100 < q < 1/2. A neighborhood in the first range carries the uniform Lipschitz bound. In the second range the centers are locally the singleton {0}, by the high-ratio exclusion theorem."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("candidate-boundary-approachable"),
                DeclarationHandle.Create(Owner + "candidate_boundary_approachable"),
                H("Transverse crossing of the missing-sum boundary"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Paper),
                Blocks(Paragraph(Text("For 0 < q < 1/3, a candidate coordinate s=4−1/q−2q^(n+1) on the real boundary of K(q) is approached by parameters where s lies in an odd-gap sum. Positive odd-gap sums approach the boundary even at zero. Transport each of the two summands at its fixed relative position in its addressed odd gap. The sum moves at speed at most 3 in the parameter, while s increases at speed at least 5. The intermediate value theorem yields a crossing arbitrarily close to q."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("not-continuous-at-of-candidate-boundary"),
                DeclarationHandle.Create(Owner + "not_continuousAt_of_candidate_boundary"),
                H("Discontinuity at every discrete boundary hit"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Paper),
                Blocks(Paragraph(Text("A boundary hit makes the full center discontinuous in both units. The candidate q−q^(n+2) belongs to the center at the hit. Nearby parameters where its coordinate is a positive odd-gap sum lose that candidate. Its neighboring indices are separated by positive gaps. The scaled bands lie below q²/2 and the upper slice starts at q, so neither can supply an approximation to the lost point. This proves the discontinuity direction of the criterion in Problem 10.4."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("candidate-persists-of-strict-or-interior"),
                DeclarationHandle.Create(Owner + "candidate_persists_of_strict_or_interior"),
                H("Persistence of a discrete distance"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Paper),
                Blocks(Paragraph(Text("For 0 < q < 1/3, a candidate with strictly negative missing-sum coordinate remains below the central cutoff. A candidate coordinate in the interior of K also persists. If nearby coordinates were positive odd-gap sums, the moving gap witnesses could be transported back into a fixed interior ball, contradicting the definition of K. Together with boundary transversality this handles every present discrete distance below q."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("upper-cutoff-recovered-of-accumulation"),
                DeclarationHandle.Create(Owner + "upper_cutoff_recovered_of_accumulation"),
                H("Recovery at a cutoff accumulated from above"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Paper),
                Blocks(Paragraph(Text("Set a=4−1/q. If a lies in the real closure of K(q)∩(a,∞), the distance q can be approximated at all sufficiently close parameters. First choose a strictly surviving missing-sum coordinate as close to a as needed, then transport it using the Hausdorff estimate for K. The strict separation from the moving cutoff keeps the transported distance in the upper slice."))),
                DescribeRole.Theorem))));
}
