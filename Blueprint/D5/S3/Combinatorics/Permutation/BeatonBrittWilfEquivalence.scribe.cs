using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutation;

internal sealed class BeatonBrittWilfEquivalenceDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Permutation/BeatonBrittWilfEquivalence.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/PermutationPatterns/beatonbritt2026poweredcatalan");

    private static Formula Count(string direction) =>
        new Formula.FunctionCall(FormulaIdentifier.Create("card"), [
            new Formula.FunctionCall(FormulaIdentifier.Create("Avoiders"), [
                F.Id("n"), new Formula.NamedConstant(FormulaIdentifier.Create(direction))])]);

    private static Formula Equality =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("n"),
            new Formula.NamedConstant(FormulaIdentifier.Create("Nat")),
            new Formula.Relation(Count("false"), FormulaRelationOperator.Equal, Count("true")));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The vincular patterns 13-24 and 24-13 have equal avoidance counts in every size.",
        H("Beaton–Britt Conjecture 6.1(2)"),
        Blocks(
            Describe.Lean(DescribeId.Create("beaton-britt-avoiders"),
                DeclarationHandle.Create(Prefix + "Avoiders"),
                H("The two avoidance classes"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "Avoiders n b consists of lists p permuting 1 through n. For zero-based positions i and j with i+1<j and j+1<p.length, the list must avoid p[i]<p[j]<p[i+1]<p[j+1] when b is false and p[j]<p[i]<p[j+1]<p[i+1] when b is true. The two adjacent pairs may immediately follow one another."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("beaton-britt-wilf-equivalence"),
                DeclarationHandle.Create(Prefix + "result"),
                H("Equality of the avoidance counts"), StatementSource.FromAuthor(Disp(Equality)),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For every natural n, including zero, the two classes have the same Nat.card. Split a list into maximal strictly increasing runs, reverse their order, and normalize by swapping adjacent runs whenever the maximum of the left run is below the minimum of the right run. The swaps strictly decrease the number of increasing pairs of disjoint run intervals. Overlapping swap choices rejoin by transitivity of the interval order, and disjoint swaps commute.")),
                    Paragraph(Text("At a normal form, no increasing pair straddles a run boundary. The two increasing pairs in a crossing belong to distinct runs with overlapping intervals, so the swaps preserve their order. Run reversal exchanges the forbidden orderings. Reversal turns a swap into a swap in the opposite direction, so a second reversal and normalization recover the original runs. The resulting maps preserve list permutations and define an Equiv. Nat.card_congr gives the displayed equality."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("beaton-britt-vincular-wilf-equivalence"), ResolutionKind.Proved))),
        []));
}
