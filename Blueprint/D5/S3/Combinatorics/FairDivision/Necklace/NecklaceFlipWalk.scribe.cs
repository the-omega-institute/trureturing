using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.FairDivision.Necklace;

internal sealed class NecklaceFlipWalkDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/FairDivision/Necklace/NecklaceFlipWalk";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Words/alonetal2026fairnecklaces");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An open necklace with even colour multiplicities has a walk to the complementary fair bisection within k+1 cuts.",
        H("A fair flip walk to the complementary bisection"),
        Blocks(
            Paragraph(Text("Write n for the number of beads and k for the number of colours. When n ≤ k+2 all completions are within the cut budget. Same-colour exchanges connect the fair completions of the empty partial assignment.")),
            Paragraph(Text("For n > k+2 set q = n−k−2. Under the assumption that no component is fixed by complementation, choose opposite signs on each pair of complementary components. If some full completion exceeds k+1 cuts, the exact maximum-cut identity and its attaining completion put the transformed run count in the first magnitude range 1 through q. The sign is the first transformed sign.")),
            Paragraph(Text("If every full completion is within budget and one sign exceeds its quota in some colour, use the least such colour and its overfilled sign in the next k magnitudes. In the remaining case choose a fair completion. All fair completions of that partial word lie in one bounded component, whose chosen sign supplies magnitude q+k+1 = n−1.")),
            Paragraph(Text("This labelling is odd. Equal labels in magnitude on comparable words force equal signs within each range, by the first transformed sign rule, persistence of overfill, or the common completion component. The octahedral Tucker lemma gives a complementary comparable pair. Thus a component is fixed by complementation.")),
            Describe.Lean(
                DescribeId.Create("necklace-flip-walk-cuts"),
                DeclarationHandle.Create(Module + ".cuts"),
                H("Cuts"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("Read the assignment in bead order and count changes between consecutive signs."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("necklace-flip-walk-bisection"),
                DeclarationHandle.Create(Module + ".Bisection"),
                H("Bisection"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("An ordered fair assignment within the chosen cut budget."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("necklace-flip-walk-flip-graph"),
                DeclarationHandle.Create(Module + ".flipGraph"),
                H("Flip graph"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("Connect bounded fair bisections by exchanging two opposite signs of the same colour at any two positions."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("necklace-flip-walk-flip-graph-adj-iff"),
                DeclarationHandle.Create(Module + ".flip_graph_adj_iff"),
                H("Flip graph adj iff"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("An edge is exactly the removal of a positive bead and insertion of a negative bead of the same colour into the positive set."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("necklace-flip-walk-cuts-compl"),
                DeclarationHandle.Create(Module + ".cuts_compl"),
                H("Cuts compl"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Exchanging the shares preserves the cut count."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("necklace-flip-walk-fair-compl"),
                DeclarationHandle.Create(Module + ".fair_compl"),
                H("Fair compl"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Exchanging the shares preserves equality of both side counts in each colour."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("necklace-flip-walk-complement"),
                DeclarationHandle.Create(Module + ".complement"),
                H("Complement"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("Exchange the positive and negative shares of a bounded fair bisection."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("necklace-flip-walk-complement-complement"),
                DeclarationHandle.Create(Module + ".complement_complement"),
                H("Complement complement"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Exchanging the shares twice recovers the bisection."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("necklace-flip-walk-complement-iso"),
                DeclarationHandle.Create(Module + ".complementIso"),
                H("Complement iso"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Share exchange is an automorphism of the fair flip graph."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("necklace-flip-walk-small-necklace"),
                DeclarationHandle.Create(Module + ".small_necklace"),
                H("Small necklace"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Under even colour counts, a necklace of at most k+2 beads has a walk from a fair bisection to its complement in the graph with budget k+1. The empty necklace permits a walk of length zero."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("necklace-flip-walk-positional"),
                DeclarationHandle.Create(Module + ".positional"),
                H("Positional"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Read a consistent signed set as an optional sign at each bead position."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("necklace-flip-walk-positional-eq-some"),
                DeclarationHandle.Create(Module + ".positional_eq_some"),
                H("Positional eq some"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The positional readout specifies a sign exactly when the signed pair belongs to the word."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("necklace-flip-walk-positional-word"),
                DeclarationHandle.Create(Module + ".positionalWord"),
                H("Positional word"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Read the positional partial assignment as a list in bead order."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("necklace-flip-walk-exists-fair-flip-walk"),
                DeclarationHandle.Create(Module + ".exists_fair_flip_walk"),
                H("Fair flip walk to the complementary bisection"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For any colour map from Fin n to Fin k with even fibre sizes, some vertex of the fair flip graph with cut budget k+1 has a walk to its complement. The walk may flip the same bead more than once. This is Conjecture 4.13 of arXiv:2612.09956v1, §4.7, p. 16."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("alon-grabarz-grytczuk-wieclawska-2026-conjecture-4-13"), ResolutionKind.Proved)))));
}
