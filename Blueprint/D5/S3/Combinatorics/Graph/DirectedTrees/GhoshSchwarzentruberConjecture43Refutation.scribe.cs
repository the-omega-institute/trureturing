using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.DirectedTrees;

internal sealed class GhoshSchwarzentruberConjecture43RefutationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/DirectedTrees/GhoshSchwarzentruberConjecture43Refutation.";

    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/DirectedGraphs/ghoshschwarzentruber2026counting");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A majority formula reads the distinguished vertex and has constant probability one third under full Boolean bias.",
        H("Ghosh–Schwarzentruber Conjecture 43"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("conjecture-43"),
                DeclarationHandle.Create(Prefix + "claim"),
                H("The proposed zero–one law under full Boolean bias"),
                StatementSource.FromAuthor(Disp(ClaimFormula())),
                AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text(
                        "Appendix B.1, Definition 40 and Conjecture 43, assert that full Boolean bias "
                        + "forces the probability sequence of every majority formula to converge to zero or one. "
                        + "Lean uses all majority formulas over the two atoms of Example 42. "
                        + "The grammar allows atoms, negation, disjunction and recursive comparisons of two successor counts. "
                        + "Conjunction is expressed using negation and disjunction.")),
                    Paragraph(Text(
                        "Appendix B.1 specifies independent atom truth values for Boolean probabilities and leaves "
                        + "the biased graph measure implicit. Each vertex in this model receives an independent copy "
                        + "of the product valuation with marginals one third and one fifth. Independently, "
                        + "the adjacency matrix is uniform over all Boolean matrices, including its diagonal. "
                        + "As in Section 4.1, the distinguished vertex is fixed. The Lean sequence indexes graph order "
                        + "by one plus its natural index.")),
                    Paragraph(Text(
                        "The full-bias premise is injectivity of eventMass on subsets of the four valuations. "
                        + "This is equivalent to Definition 40 because Boolean equivalence is equality of truth sets "
                        + "and every such subset can be expressed by a disjunction of valuation minterms."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("conjecture-43-counterexample"),
                DeclarationHandle.Create(Prefix + "result"),
                H("A majority formula with constant interior probability"),
                StatementSource.FromAuthor(Disp(new Formula.Not(F.Id("claim")))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "The witness is p ∧ (#q ≥ #(q ∧ ¬q)). The right successor count vanishes at every "
                        + "vertex, and the left count is nonnegative. The existing counting-modal evaluator therefore "
                        + "gives exactly the truth value of p at the distinguished vertex, for every adjacency "
                        + "matrix and valuation.")),
                    Paragraph(Text(
                        "One draw is a pair of independent uniform choices from three and five possibilities. "
                        + "Truth of each atom means its corresponding choice is zero. In the valuation order "
                        + "(true, true), (true, false), (false, true), (false, false), the fiber sizes are "
                        + "one, four, two and eight. The complement of one fifth is four fifths. "
                        + "Their distinct powers of two yield distinct masses for all sixteen Boolean events "
                        + "by uniqueness of binary expansion.")),
                    Paragraph(Text(
                        "Every fixed draw at the distinguished vertex has the same number of extensions to "
                        + "the other vertices and to the adjacency matrix. These factors cancel in the count ratio. "
                        + "Five of the fifteen draws satisfy p, giving probability one third at each positive "
                        + "order. The constant sequence converges to one third, and uniqueness of its limit "
                        + "rules out both endpoints.")),
                    Paragraph(Text(
                        "The literal Section 4.1 ratio takes one draw per vertex from the four valuations themselves. "
                        + "Two of those draws satisfy p, giving the same witness probability one half at each "
                        + "positive order. That law gives p and q equal probabilities and fails full Boolean bias."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("ghosh-schwarzentruber-2026-conjecture-43"),
                    ResolutionKind.Refuted)))));

    private static Formula ClaimFormula()
    {
        var f = F.Id("f");
        var l = F.Id("l");
        var endpoint = new Formula.Logic(
            new Formula.Relation(l, FormulaRelationOperator.Equal, D(0)),
            FormulaLogicOperator.Or,
            new Formula.Relation(l, FormulaRelationOperator.Equal, D(1)));
        var convergence = Call("Tendsto", Call("biasedProbability", f), F.Id("atTop"), Call("nhds", l));
        var limit = new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create("l"), F.Id("Real"),
            new Formula.Logic(convergence, FormulaLogicOperator.And, endpoint));
        var all = new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("f"), F.Id("Formula"),
            new Formula.Logic(Call("Majority", f), FormulaLogicOperator.Implies, limit));
        return new Formula.Logic(Call("Injective", F.Id("eventMass")), FormulaLogicOperator.Implies, all);
    }

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.Apply(F.Id(name), [.. arguments]);
}
