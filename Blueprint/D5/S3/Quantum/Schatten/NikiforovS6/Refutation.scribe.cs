using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Schatten.NikiforovS6;

internal sealed class RefutationDocument : IScribeDocumentDefinition
{
    private const string Domain = "D5/S3/Quantum/Schatten/NikiforovS6";
    private static LibraryNoteRef Extrema =>
        LibraryNoteRef.Create("D5/L/Eigenstructure/nikiforov2015extrema");
    private static LibraryNoteRef Survey =>
        LibraryNoteRef.Create("D5/L/Eigenstructure/nikiforov2016beyondgraphenergy");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Nikiforov’s class of symmetric sign matrices with six equal nonzero singular values is empty.",
        H("Nikiforov’s rank-six question"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("nikiforov-s6-claim"),
                DeclarationHandle.Create(Domain + "/SpectralReduction.claim"),
                H("The existence claim"),
                StatementSource.FromAuthor(Disp(Rel(Named("claim"), FormulaRelationOperator.Equal, Par(Claim())))),
                AssessedProvenance.FromLiterature(Extrema),
                Blocks(Paragraph(Text("Question 2.20 in Extrema of graph eigenvalues, arXiv:1502.00359v1, "
                    + "and Question 3.12 in Beyond graph energy, arXiv:1510.02850v2, both ask whether S₆ is empty. "
                    + "The singular values are the square roots of the eigenvalues of the real Gram matrix AᵀA, "
                    + "listed with multiplicity. Rank six gives exactly six nonzero values."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("nikiforov-s6-result"),
                DeclarationHandle.Create(Domain + "/Refutation.result"),
                H("Nonexistence at every order"),
                StatementSource.FromAuthor(Disp(new Formula.Not(Par(Claim())))),
                AssessedProvenance.FromRepo(Extrema, Survey),
                Blocks(
                    Paragraph(Text("For order n the squared Frobenius norm is n², so the common nonzero "
                        + "singular value is n/√6. The integer trace and the irrationality of √6 give "
                        + "three eigenvalues of each sign. A simultaneous row and column sign change "
                        + "normalizes a positive diagonal row to ones.")),
                    Paragraph(Text("The six independent core columns give a nonsingular principal block B "
                        + "and realize the whole matrix as U B⁻¹ Uᵀ. Its row types are determined by five signs. "
                        + "The spectral projection bounds each type frequency by 1/6 and trace zero gives "
                        + "mass 1/2 in each diagonal-sign class.")),
                    Paragraph(Text("The weighted Gram matrix C satisfies C + (408/1000)B ≥ 0 and "
                        + "C − (408/1000)B ≥ 0 in the positive semidefinite order. Integer quadratic tests "
                        + "combine these inequalities against the sum of the three largest coefficients "
                        + "in each sign class. The core orbit calculation covers all 32,768 normalized cores. "
                        + "The 169 eligible representatives yield 2,827 maximal compatible extensions, "
                        + "with 10 deficient sign classes and 2,817 strict rational separations."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("nikiforov-2015-rank-six-sign-matrices"),
                    ResolutionKind.Refuted)))));

    private static Formula Claim()
    {
        var n = F.Id("n");
        var a = F.Id("A");
        var s = F.Id("s");
        var i = F.Id("i");
        var fin = Apply("Fin", n);
        var reals = Seq(Mathbb, Grp(F.Id("R")));
        var naturals = Seq(Mathbb, Grp(F.Id("N")));
        var singular = Apply("gramSingularValue", a, i);
        var values = Quant(Forall, i, fin,
            Or(Rel(singular, FormulaRelationOperator.Equal, D(0)),
                Rel(singular, FormulaRelationOperator.Equal, s)));
        return Quant(Exists, n, naturals,
            Quant(Exists, a, Apply("Matrix", fin, fin, reals),
                And(Apply("IsSymm", a), And(Apply("IsSignMatrix", a),
                    And(Rel(Apply("rank", a), FormulaRelationOperator.Equal, D(6)),
                        Quant(Exists, s, reals,
                            And(Rel(D(0), FormulaRelationOperator.LessThan, s), values)))))));
    }

    private static Formula Quant(Formula token, Formula variable, Formula type, Formula body) =>
        Seq(token, Sp, Par(Seq(variable, Colon, Sp, type)), Comma, Sp, Par(body));

    private static Formula Named(string name) => Seq(Operatorname, Grp(F.Id(name)));
    private static Formula Apply(string name, params Formula[] args) => new Formula.Apply(Named(name), [.. args]);
    private static Formula Par(Formula f) => Seq(Open, f, Close);
    private static Formula Rel(Formula a, FormulaRelationOperator op, Formula b) => new Formula.Relation(a, op, b);
    private static Formula And(Formula a, Formula b) => new Formula.Logic(Par(a), FormulaLogicOperator.And, Par(b));
    private static Formula Or(Formula a, Formula b) => new Formula.Logic(Par(a), FormulaLogicOperator.Or, Par(b));
}
