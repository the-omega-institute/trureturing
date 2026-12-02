using StrataLint.Engine;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Walks;

internal sealed class Q61CriticalPotentialDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/Walks/Q61CriticalPotential";
    private const string Digest =
        "Critical min-plus dual, physical horizon bounds and compact tight uncut paths.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        Digest,
        H("Critical potentials for physical marked returns"),
        Blocks(
            Paragraph(Text("Meyerovitch and Young's equation (6) uses a preselected legal Alice word "
                + "and Bob's minimum payoff with both endpoints free. Section 19 of the theory develops "
                + "the critical potential for exact two-state min-plus returns, a dependency of the "
                + "signed interval-exchange argument in §20. "
                + "https://arxiv.org/html/2603.21449v1#S4.E6 "
                + "https://arxiv.org/html/2603.21449v1#S6.Thmlemma1 "
                + "https://github.com/the-omega-institute/trureturing-source-theories/pull/64 "
                + "https://github.com/the-omega-institute/trureturing-source-theories/pull/65")),
            Describe.Lean(
                DescribeId.Create("center-increment"),
                DeclarationHandle.Create(Module + ".step_gain"),
                H("The actual center gain includes clipping loss"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a label s from a centered two-score input with signed difference x, "
                    + "the gain is τₛ minus half the distance to the closed zero-penalty interval Iₛ."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("word-gain-lipschitz"),
                DeclarationHandle.Create(Module + ".wordGain_half_lipschitz"),
                H("Every word gain is half-Lipschitz"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Starting the same word at (x/2,−x/2) and (y/2,−y/2), "
                    + "the centers after the word differ by at most |x−y|/2."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("virtual-start-error"),
                DeclarationHandle.Create(Module + ".virtual_start_error"),
                H("Centered gains and zero-start free-endpoint payoffs"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Assume R ≥ 0 and every phase map preserves [−R,R]. "
                    + "For any real x and word w, its center gain G_w(x) satisfies "
                    + "W(w) − |x|/2 ≤ G_w(x) ≤ W(w) + (R+|x|)/2, where W(w) is "
                    + "the zero-start free-endpoint payoff."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("critical-potential-construction"),
                DeclarationHandle.Create(Module + ".potential_spec"),
                H("The supremum of word excesses is a Bellman subsolution"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("On an invariant strip [−R,R] with R ≥ 0, suppose W(w) ≤ cℓ(w) "
                    + "for every word. The potential H(x) = sup_w (G_w(x) − cℓ(w)) includes the empty word, "
                    + "takes values in [0,R] on the strip, is globally half-Lipschitz and satisfies "
                    + "G_s(x) + H(f_s(x)) ≤ cℓₛ + H(x) for every label and strip input."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("bounded-potential-converse"),
                DeclarationHandle.Create(Module + ".payoff_le_of_bounded_subsolution"),
                H("Repetition removes the bounded telescoping error"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a Bellman subsolution of bounded oscillation on the invariant strip, "
                    + "telescoping bounds each payoff with the oscillation as an additive error. "
                    + "Superadditivity under repetition gives W(w) ≤ cℓ(w) for every word."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("bellman-feasibility"),
                DeclarationHandle.Create(Module + ".feasible_iff"),
                H("Half-Lipschitz feasibility is equivalent to all word bounds"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For R ≥ 0 and an invariant strip, a globally half-Lipschitz Bellman "
                    + "subsolution at c exists exactly when W(w) ≤ cℓ(w) for every word."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("attained-critical-dual"),
                DeclarationHandle.Create(Module + ".critical_dual"),
                H("The least feasible coefficient is attained"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("If the durations are positive and the nonempty-word rate set is "
                    + "nonempty and bounded above, its supremum is the least feasible coefficient of "
                    + "the half-Lipschitz Bellman inequalities on the invariant strip."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("uncut-gain"),
                DeclarationHandle.Create(Module + ".uncut_step_gain"),
                H("A closed uncut guard gives the full center increment"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Membership in Iₛ, including its endpoints, gives G_s(x) = τₛ."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("tight-uncut-blocks"),
                DeclarationHandle.Create(Module + ".tight_uncut_at_every_depth"),
                H("Compactness gives tight uncut words at every depth"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For finite labels, an invariant strip with R ≥ 0, a continuous "
                    + "subsolution of oscillation at most R and durations bounded above by L > 0, "
                    + "assume NearOptimalUncut. For every N and ε > 0 there is a word w of at least "
                    + "N labels with an uncut start x in the strip and G_w(x) − cℓ(w) ≥ −εℓ(w). "
                    + "All successive phases stay in the strip and each input lies in its closed guard. "
                    + "At every depth a finite union of compact uncut start sets then yields a word and "
                    + "start with zero total Bellman slack."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("infinite-tight-uncut"),
                DeclarationHandle.Create(Module + ".infinite_tight_uncut"),
                H("An infinite tight uncut path retains actual labels"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("With the same invariant strip, finite labels, upper duration bound "
                    + "and NearOptimalUncut hypothesis, a half-Lipschitz subsolution gives an infinite "
                    + "sequence of phases xₙ and original labels sₙ. Nested nonempty compact start sets "
                    + "and finiteness of labels give xₙ ∈ [−R,R] ∩ Iₛₙ, xₙ₊₁ = fₛₙ(xₙ), and "
                    + "τₛₙ − cℓₛₙ = H(xₙ) − H(xₙ₊₁) for every n."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("physical-rate-set"),
                DeclarationHandle.Create(Module + ".returnRates_eq_capped"),
                H("Exact reduction preserves the capped physical rate set"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Each label is an actual P-to-P walk of length at most the cap, "
                    + "with its sole mark at the closing edge. If marked edges carry wrapped return "
                    + "matrices and target P, the exact compressed products with their original edge "
                    + "counts give precisely the capped physical free-endpoint rates."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("physical-critical-dual"),
                DeclarationHandle.Create(Module + ".full_return_critical_dual"),
                H("The full capped return family has the critical dual"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For finite edges, a positive-return witness, and original wrapped "
                    + "closing matrices targeting P, use D = intermarkCap(length(d.word), kStar(d,B)). "
                    + "The supremum Vcrit of the rewarded capped rates is the least half-Lipschitz "
                    + "Bellman-feasible coefficient on [−2,2] for the full return family."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("physical-critical-uncut"),
                DeclarationHandle.Create(Module + ".full_return_critical_uncut"),
                H("Near-optimal uncut physical returns give an infinite critical path"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Under the physical critical dual hypotheses, require NearOptimalUncut "
                    + "at Vcrit for the full capped return labels with their actual durations and strip "
                    + "[−2,2]. Then there exist a half-Lipschitz critical subsolution and an infinite "
                    + "path of phases and actual return labels satisfying the closed guards, the exact "
                    + "phase updates and τₛ − Vcrit ℓₛ = H(x) − H(f_s(x)) at every step."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("physical-horizon-dual"),
                DeclarationHandle.Create(Module + ".full_return_critical_horizon"),
                H("The critical coefficient is the least uniform physical horizon slope"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For finite edges, a positive-return witness, within-row difference "
                    + "bound B, nonincreasing unrewarded mean, all marks targeting P and positive reward e, "
                    + "the same capped-rate supremum is the least c admitting a constant C with "
                    + "W(u) ≤ c·length(u) + C for every original legal horizon walk u, with arbitrary "
                    + "Alice endpoints and zero-start free-endpoint Bob payoff. The proof supplies "
                    + "C = e + 4B/3 at the critical coefficient."))),
                DescribeRole.Theorem))));
}
