using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Eulerian;

internal sealed class ArborescenceVarianceRefutationDocument : IScribeDocumentDefinition
{
    private const string Prefix =
        "D5/S3/Combinatorics/Graph/Eulerian/ArborescenceVarianceRefutation.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/gilman2026arborescences");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The variance of the normalized inward-arborescence count fails the proposed joint lower bound.",
        H("Gilman's joint arborescence variance rate"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("gilman-joint-arborescence-rate"),
                DeclarationHandle.Create(Prefix + "claim"),
                H("Question 3.4, second sentence"),
                StatementSource.FromAuthor(ClaimFormula()),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "Pico Gilman asks “In particular, is the variance Θ(min(m,n)⁻¹)?” "
                    + "The notation on p. 4 permits any relative growth rate. "
                    + "For positive even n and m, V(n,m) is the variance under the uniform law on "
                    + "labeled Eulerian orientations of K_{n,m}. The observable counts spanning "
                    + "in-arborescences at left vertex zero and multiplies by "
                    + "(2/m)^(n−1)(2/n)^(m−1). One threshold N applies to both dimensions. "
                    + "[Question 3.4, p. 14](https://arxiv.org/pdf/2612.00800v1#page=14)"))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("gilman-joint-arborescence-rate-refuted"),
                DeclarationHandle.Create(Prefix + "result"),
                H("The joint rate fails"),
                StatementSource.FromAuthor(Disp(new Formula.Not(F.Id("claim")))),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "Choose positive even m above the common threshold with 2/m < c. "
                    + "There is an even n ≥ m with V(n,m) ≤ 2/m². The proof transfers the "
                    + "uniform graph law to independent balanced rows conditioned on zero column sums. "
                    + "The normalized count agrees with the Gram determinant on matched outcomes. "
                    + "The first sentence of Question 3.4 and the equal-side case remain open."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("gilman-2026-arborescence-variance"),
                    ResolutionKind.Refuted)))));

    private static Formula ClaimFormula()
    {
        var c = F.Id("c");
        var bigC = F.Id("C");
        var threshold = F.Id("N");
        var n = F.Id("n");
        var m = F.Id("m");
        var zero = Num(0);
        var min = Call("min", m, n);
        var variance = Call("V", n, m);
        var bounds = And(Le(Seq(Frac, Grp(c), Grp(min)), variance),
            Le(variance, Seq(Frac, Grp(bigC), Grp(min))));
        var dimensions = And(Le(threshold, n), And(Le(threshold, m),
            And(Lt(zero, n), And(Lt(zero, m), And(Call("Even", n), Call("Even", m))))));
        var uniform = Bind(FormulaQuantifier.Exists, ["N"], Naturals(),
            Bind(FormulaQuantifier.ForAll, ["n", "m"], Naturals(),
                new Formula.Logic(dimensions, FormulaLogicOperator.Implies, bounds)));
        return Disp(new Formula.Logic(F.Id("claim"), FormulaLogicOperator.Iff,
            Bind(FormulaQuantifier.Exists, ["c", "C"], Seq(Mathbb, Grp(F.Id("R"))),
                And(Lt(zero, c), And(Lt(zero, bigC), uniform)))));
    }

    private static Formula Naturals() => Seq(Mathbb, Grp(F.Id("N")));

    private static Formula Bind(FormulaQuantifier kind, string[] names, Formula domain, Formula body) =>
        new Formula.BindMany(kind, [.. names.Select(name =>
            new Formula.BoundVariable(FormulaIdentifier.Create(name), domain))], body);

    private static Formula And(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.And, right);

    private static Formula Le(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);

    private static Formula Lt(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThan, right);
}
