using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.ShrunkenGrassmannian;

internal sealed class FiveCycleRefutationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/ShrunkenGrassmannian/FiveCycleRefutation.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/CayleyGrowth/chervov2026cayleypy4");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The five-cycle clause of CayleyPy-4 Conjecture 16 fails at arbitrarily large parameters under both readings of the diameter.",
        H("Asymptotic refutation of the five-cycle formula"),
        Blocks(
            Paragraph(
                Text("The four-cycle counterexample already refutes Conjecture 16 under both readings. See "),
                Ref("D5/S3/Combinatorics/ShrunkenGrassmannianConjectureSixteenRefutation.result"),
                Text(". The result below also rules out the eventual equality for the five-cycle formula alone.")),
            Describe.Lean(
                DescribeId.Create("cayley-sixteen-five-claim"), DeclarationHandle.Create(Prefix + "claim"),
                H("The eventual five-cycle formula"), StatementSource.FromAuthor(ClaimFormula()),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "In arXiv:2603.22195v1, section 8.8, pages 73–75, the vertices are binary words of length N with L zeros. A move rotates a window of five consecutive letters in either direction. The paper asserts the formula for sufficiently large N, L and N − L, ranging over both ordered counts. The two readings are the eccentricity at the central word 0^L 1^(N−L) and the all-pairs diameter. A common cutoff suffices since it can be taken at least as large as each individual cutoff."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("cayley-sixteen-five-result"), DeclarationHandle.Create(Prefix + "result"),
                H("Refutation of eventual equality under either reading"),
                StatementSource.FromAuthor(Disp(new Formula.Not(ClaimBody()))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Write a word as a prefix, a window of length k and a suffix. Complement commutes with both rotations. Reversal puts the window at the old suffix length and interchanges the two rotations. Both maps preserve the move budget by induction, and applying either involution twice gives the converse. Complement swaps the zero and one counts. Reverse-complement also sends the central word to the central word with the counts swapped. The sets of admissible move budgets are equal for the corresponding vertex sets and, for eccentricity, the corresponding central words.")),
                    Paragraph(Text(
                        "For N = 8t + 3, the complementary counts are 4t + 1 and 4t + 2. The indicator term vanishes since N is 3 modulo 4. At the two counts the floor quotients of (LN + 2)/4 are 8t² + 5t + 1 and 8t² + 7t + 2, and those of L²/8 are 2t² + t and 2t² + 2t. The resulting formula values are 4t² + 3t + 1 and 4t² + 3t + 2. Each graph statistic is equal at the two ordered counts, so at least one formula value fails for that statistic. Taking t larger than any given cutoff proves the refutation."))),
                DescribeRole.Theorem)),
        []));

    private static Formula ClaimFormula() => Disp(new Formula.Logic(
        F.Id("claim"), FormulaLogicOperator.Iff, ClaimBody()));

    private static Formula ClaimBody() =>
        Seq(Open, new Formula.Logic(Eventual("ecc"), FormulaLogicOperator.Or, Eventual("diam")), Close);

    private static Formula Eventual(string statistic)
    {
        Formula l = F.Id("L"), n = F.Id("N"), c = F.Id("C");
        Formula ones = new Formula.Binary(n, FormulaBinaryOperator.Subtract, l);
        Formula range = And(And(AtMost(c, l), AtMost(c, ones)),
            And(AtMost(l, n), new Formula.Relation(D(5), FormulaRelationOperator.LessThan, n)));
        Formula value = new Formula.Relation(
            Call(statistic, D(5), l, n), FormulaRelationOperator.Equal, Call("formulaFive", l, n));
        Formula implication = new Formula.Logic(Seq(Open, range, Close), FormulaLogicOperator.Implies, value);
        return Seq(Open, Bind(FormulaQuantifier.Exists, "C",
            Bind(FormulaQuantifier.ForAll, "L", Bind(FormulaQuantifier.ForAll, "N", implication))), Close);
    }

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. arguments]);

    private static Formula Bind(FormulaQuantifier quantifier, string variable, Formula body) =>
        new Formula.Bind(quantifier, FormulaIdentifier.Create(variable), Seq(Mathbb, Grp(F.Id("N"))), body);

    private static Formula AtMost(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);

    private static Formula And(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.And, right);
}
