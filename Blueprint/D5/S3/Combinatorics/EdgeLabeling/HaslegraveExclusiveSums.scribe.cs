using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.EdgeLabeling;

internal sealed class HaslegraveExclusiveSumsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/EdgeLabeling/HaslegraveExclusiveSums.";
    private static readonly LibraryNoteRef Haslegrave =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/haslegrave2023sumindex");
    private static readonly LibraryNoteRef Harrington =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/harrington2022sumindex");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Ternary incidence digits bound the exclusive sum number in terms of the sum index.",
        H("Haslegrave Question 5.4"),
        Blocks(
            Definition("edgeSums", "Distinct edge sums",
                "Take the image of the ordered adjacent vertex pairs under addition of their integer labels. "
                + "Reversing the endpoints gives the same sum."),
            Definition("sumIndex", "Sum index",
                "The least attained cardinality of the distinct edge sums over all injective "
                + "integer vertex labellings."),
            Definition("ExclusiveLabelling", "Exclusive sum labelling",
                "Adjoin r isolated vertices by taking the disjoint graph sum with the edgeless graph "
                + "on Fin r. Use distinct positive integer labels. A pair of distinct augmented vertices "
                + "is adjacent exactly when its label sum is an augmented vertex label. A label is the "
                + "sum on an edge exactly when it belongs to an added vertex. An unused added isolate "
                + "can be discarded when minimizing r."),
            Definition("exclusiveSumNumber", "Exclusive sum number",
                "The least r admitting an exclusive sum labelling of the augmented graph."),
            Definition("PositiveRepresentation", "Positive two-set representation",
                "An injective positive integer labelling identifies the vertices with its image S. "
                + "A distinct pair is adjacent exactly when its sum belongs to a finite positive set T."),
            Definition("twoSetMinimum", "Minimum size of the second set",
                "Proposition 1.3 identifies the least attainable size of T with the exclusive sum number. "
                + "Disjointness of S and T alone is insufficient for the printed converse. For instance, "
                + "S = {1, 2, 4} and T = {3} admit an unintended edge from 1 to 3 if all labels are "
                + "assigned directly. Discard unused elements of T. Translate the original labels "
                + "into [L, L + D] and the edge sums by twice the same shift. With L > 2D, each "
                + "old-old sum exceeds all old labels and every sum involving an added vertex exceeds "
                + "all labels. Every added vertex represents an actual edge sum."),
            Describe.Lean(
                DescribeId.Create("haslegrave-exclusive-claim"), DeclarationHandle.Create(Prefix + "claim"),
                H("The uniform existential in Question 5.4"),
                StatementSource.FromAuthor(Disp(new Formula.Logic(
                    F.Id("claim"), FormulaLogicOperator.Iff, ClaimBody()))),
                AssessedProvenance.FromLiterature(Haslegrave),
                Blocks(Paragraph(Text(
                    "K bounds the sum index independently of the order n and of the threshold N. "
                    + "G ranges over all simple graphs on Fin n, including the empty graph and graphs "
                    + "with isolated vertices. Finite vertex sets can be relabelled by Fin n."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("haslegrave-exclusive-result"), DeclarationHandle.Create(Prefix + "result"),
                H("The exclusive sum number is bounded at bounded sum index"),
                StatementSource.FromAuthor(Disp(new Formula.Not(ClaimBody()))),
                AssessedProvenance.FromRepo(Haslegrave, Harrington),
                Blocks(Paragraph(Text(
                    "Start with an injective labelling attaining sum index k. Append one ternary incidence "
                    + "digit per edge-sum value to each label, keeping the original label in the high block. "
                    + "A collision with an edge sum forces agreement of the original sum and all ternary "
                    + "digits. The digit for that edge's original sum is two, hence both vertices have "
                    + "the incidence bit. Integer cancellation and injectivity make the partner unique, "
                    + "as in the matching-colour argument of Harrington et al., Theorem 2.1. The matching "
                    + "digit is fixed, so each of the k colours gives at most 3 to the power k minus one "
                    + "refined sums. Interval translation produces positive exclusive labels. Edgeless "
                    + "graphs use zero added vertices. Taking N = K times 3 to the power K minus one "
                    + "contradicts the asserted strict excess for every natural K."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("haslegrave-exclusive-sum-bounded-sum-index"),
                    ResolutionKind.Refuted))),
        []));

    private static DocumentBlock Definition(string name, string title, string text) => Describe.Lean(
        DescribeId.Create("haslegrave-exclusive-" + name.ToLowerInvariant()),
        DeclarationHandle.Create(Prefix + name), H(title), StatementSource.WithoutFormula(),
        AssessedProvenance.FromLiterature(Haslegrave),
        Blocks(Paragraph(Text(text))), DescribeRole.Definition);

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);

    private static Formula Bind(FormulaQuantifier quantifier, string variable, Formula type, Formula body) =>
        new Formula.Bind(quantifier, FormulaIdentifier.Create(variable), type, body);

    private static Formula ClaimBody()
    {
        Formula naturals = Seq(Mathbb, Grp(F.Id("N")));
        Formula graph = F.Id("G");
        Formula inequalities = new Formula.Logic(
            new Formula.Relation(Call("sumIndex", graph), FormulaRelationOperator.LessThanOrEqual, F.Id("K")),
            FormulaLogicOperator.And,
            new Formula.Relation(F.Id("N"), FormulaRelationOperator.LessThan, Call("exclusiveSumNumber", graph)));
        return Bind(FormulaQuantifier.Exists, "K", naturals,
            Bind(FormulaQuantifier.ForAll, "N", naturals,
                Bind(FormulaQuantifier.Exists, "n", naturals,
                    Bind(FormulaQuantifier.Exists, "G", Call("SimpleGraph", Call("Fin", F.Id("n"))),
                        inequalities))));
    }
}
