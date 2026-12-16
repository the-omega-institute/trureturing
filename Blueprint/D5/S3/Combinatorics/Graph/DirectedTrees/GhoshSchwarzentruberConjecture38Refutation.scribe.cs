using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.DirectedTrees;

internal sealed class GhoshSchwarzentruberConjecture38RefutationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/DirectedTrees/GhoshSchwarzentruberConjecture38Refutation.";

    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/DirectedGraphs/ghoshschwarzentruber2026counting");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A depth-two counting formula separates the recursive probability from every adherence point of the equal-branching sequence.",
        H("Ghosh–Schwarzentruber Conjecture 38"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("conjecture-38"),
                DeclarationHandle.Create(Prefix + "claim"),
                H("The source-compatible adherence assertion"),
                StatementSource.FromAuthor(Disp(ClaimFormula())),
                AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text(
                        "Conjecture 38 in Section 6.3, page 16, says that for every fixed counting-modal "
                        + "formula f, the recursive limit L(f) is an adherence point of its finite "
                        + "equal-branching tree probabilities. Its quantifiers, expressed on positive "
                        + "branching indices, appear below.")),
                    new DocumentBlock.DisplayFormula(Adherence(F.Id("KSharpFormula"), Call("L", F.Id("f")))),
                    Paragraph(Text(
                        "In the Lean statement above, Formula is the two-atom grammar at all depths. "
                        + "SourceCompatible means that the finite values obey the count ratio for "
                        + "formulas of depth at most two and that the recursive values obey the "
                        + "depth-one identity for the inner formula and the singleton rule for the "
                        + "outer formula. The existentially quantified reading selects either form "
                        + "of the singleton rule.")),
                    Paragraph(Text(
                        "Lean uses limUnder for the recursive sequence. At the witness the proof "
                        + "establishes convergence to one and rewrites limUnder by that actual limit. "
                        + "The paper's all-formula assertion would imply the Lean claim by restriction "
                        + "to the two atoms, provided its sequences agree with these source clauses. "
                        + "The proof needs no limit-existence theorem for arbitrary formulas."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("conjecture-38-counterexample"),
                DeclarationHandle.Create(Prefix + "result"),
                H("Recursive probability one and diagonal limit zero"),
                StatementSource.FromAuthor(Disp(new Formula.Not(F.Id("claim")))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Use two distinct atoms p and q. The inner formula tests equality of their "
                        + "successor counts, encoded by two opposite weak inequalities. The outer formula "
                        + "says that no child satisfies the inner formula, encoded by nonnegativity of "
                        + "the negative count. Definitions 3, 5 and 8 give the truth rules, modal depths "
                        + "one and two, and direct subformula sets consisting of p and q, and of the "
                        + "inner formula alone, respectively.")),
                    Paragraph(Text(
                        "Section 4.2 defines the finite probability as the ratio of satisfying "
                        + "labelled trees to all labelled trees at the formula's modal depth. This "
                        + "count ratio governs the model. The displayed denominator uses the binary "
                        + "vertex count. For equal branching n and depth d the indexed count is the "
                        + "sum of n to the powers zero through d. Example 10 and Fact 15 distinguish "
                        + "the child positions. For r children at the root and m leaves per child, "
                        + "the two-atom sample has four labels at each of 1 + r + rm vertices.")),
                    Paragraph(Text(
                        "At one child, complement the q-labelled leaf subset. A tie is now a choice "
                        + "of m positions among two disjoint m-element index sets. Its probability a_m "
                        + "is the central binomial coefficient divided by four to the power m. "
                        + "Independent leaf blocks give the root probability (1 − a_m) raised to r, "
                        + "with the unused upper labels cancelling in the ratio.")),
                    Paragraph(Text(
                        "The central-binomial recurrence gives square bounds with lower bound 1/(4m) "
                        + "and upper bound 1/(2m + 1) for positive m. Thus a_m tends to zero and m times "
                        + "a_m tends to infinity. The diagonal is bounded above by exp(−n a_n), so it "
                        + "tends to zero. Each positive diagonal index still has positive mass. "
                        + "At fixed r the limit as m grows is one.")),
                    Paragraph(Text(
                        "For fixed positive r, Section 6.2 supplies the depth-one identity. "
                        + "Definition 26 literally prescribes the mass of occurrence at some successor. "
                        + "The indicator equation after Fact 30 prescribes the marginal at each indexed "
                        + "successor. The prescribed limit is zero. Finite nonnegative weights imply that "
                        + "either condition puts all mass on the all-false child truth table. Definition "
                        + "13 substitutes that table's count into the outer inequality. Lean checks "
                        + "that this local test gives the same truth value as evaluating the outer "
                        + "formula on a labelled tree. The all-false point mass realizes both readings, "
                        + "and either gives root probability one for every positive r even when child "
                        + "truth values may be dependent.")),
                    Paragraph(Text(
                        "For tolerance one half, the convergence of the diagonal gives a cutoff after "
                        + "which every positive branching factor violates the adherence inequality. "
                        + "All strictly increasing subsequences have limit zero. The proof uses only "
                        + "the witness clauses of the recursive construction."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("ghosh-schwarzentruber-2026-conjecture-38"),
                    ResolutionKind.Refuted)))));

    private static Formula ClaimFormula()
    {
        var formula = F.Id("Formula");
        var sequence = new Formula.TypeArrow(formula, new Formula.TypeArrow(F.Id("Nat"), F.Id("Real")));
        return Exists("reading", F.Id("Reading"), Exists("muT", sequence, Exists("muPrime", sequence,
            new Formula.Logic(Call("SourceCompatible", F.Id("reading"), F.Id("muT"), F.Id("muPrime")),
                FormulaLogicOperator.And,
                Adherence(formula, Call("limUnder", F.Id("atTop"), Call("muPrime", F.Id("f"))))))));
    }

    private static Formula Adherence(Formula formula, Formula limit)
    {
        var eps = F.Id("eps");
        var n = F.Id("n");
        var difference = new Formula.Binary(
            Call("muT", F.Id("f"), n), FormulaBinaryOperator.Subtract, limit);
        var tail = new Formula.Logic(
            new Formula.Relation(Call("max", D(1), F.Id("N")), FormulaRelationOperator.LessThanOrEqual, n),
            FormulaLogicOperator.And,
            new Formula.Relation(new Formula.Absolute(difference), FormulaRelationOperator.LessThan, eps));
        return ForAll("f", formula, ForAll("eps", F.Id("Real"), new Formula.Logic(
            new Formula.Relation(D(0), FormulaRelationOperator.LessThan, eps),
            FormulaLogicOperator.Implies,
            ForAll("N", F.Id("Nat"), Exists("n", F.Id("Nat"), tail)))));
    }

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.Apply(F.Id(name), [.. arguments]);

    private static Formula ForAll(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);

    private static Formula Exists(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), type, body);
}
