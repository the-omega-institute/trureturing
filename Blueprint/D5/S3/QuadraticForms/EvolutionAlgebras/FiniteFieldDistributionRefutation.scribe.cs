using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuadraticForms.EvolutionAlgebras;

internal sealed class FiniteFieldDistributionRefutationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/QuadraticForms/EvolutionAlgebras/FiniteFieldDistributionRefutation.";
    private static readonly LibraryNoteRef Survey =
        LibraryNoteRef.Create("D5/L/QuadraticForms/kaygorodov2026evolution");
    private static readonly LibraryNoteRef Liu =
        LibraryNoteRef.Create("D5/L/QuadraticForms/liu2026countingperfectevolution");

    private static Formula Name(string name) => Seq(Operatorname, Grp(F.Id(name)));

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.Apply(Name(name), [.. arguments]);

    private static Formula Bind(FormulaQuantifier quantifier, string name, Formula type, Formula body) =>
        new Formula.Bind(quantifier, FormulaIdentifier.Create(name), type, body);

    private static Formula All(string name, Formula type, Formula body) =>
        Bind(FormulaQuantifier.ForAll, name, type, body);

    private static Formula Less(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThan, right);

    private static Formula Implies(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Implies, right);

    private static Formula ClaimFormula()
    {
        var naturals = Seq(Mathbb, Grp(F.Id("N")));
        var reals = Seq(Mathbb, Grp(F.Id("R")));
        var n = F.Id("n");
        var k = F.Id("k");
        var e = F.Id("e");
        var threshold = F.Id("Q");
        var p = F.Id("p");
        var r = F.Id("r");
        var field = Call("GaloisField", p, r);
        var difference = new Formula.Binary(Call("idempotentMass", n, field, k),
            FormulaBinaryOperator.Subtract, Call("permutationMass", n, k));
        var largeField = new Formula.Relation(threshold, FormulaRelationOperator.LessThanOrEqual,
            Call("card", field));
        var atField = All("r", naturals,
            Implies(Less(D(0), r), Implies(largeField, Less(new Formula.Absolute(difference), e))));
        var atPrime = All("p", naturals,
            Seq(OpenBracket, Call("Fact", Call("Prime", p)), CloseBracket, Sp, atField));
        var nearLimit = Bind(FormulaQuantifier.Exists, "Q", naturals, atPrime);
        var atCount = All("k", naturals, All("e", reals, Implies(Less(D(0), e), nearLimit)));
        var claim = All("n", naturals, Implies(Less(D(0), n), atCount));
        return new Formula.Relation(Name("claim"), FormulaRelationOperator.Equal, Seq(Open, claim, Close));
    }

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A characteristic-two refutation of the finite-field idempotent-count distribution consequence of Conjecture 2.",
        H("Finite-field idempotent counts along powers of two"), Blocks(
            Describe.Lean(DescribeId.Create("claim"), DeclarationHandle.Create(Prefix + "claim"),
                H("The finite-field distribution claim"), StatementSource.FromAuthor(Disp(ClaimFormula())),
                AssessedProvenance.FromLiterature(Survey), Blocks(
                    Paragraph(Text("Conjecture 2, page 27, predicts this convergence for fixed positive dimension as the finite-field order grows. "
                        + "The real tolerance is e, and the threshold Q must work for every prime p and positive exponent r. "
                        + "GaloisField(p, r) has cardinality p to the power r and represents the finite field of that order. "
                        + "The mass formulation is the pointwise convergence of the probabilities at every nonnegative integer count.")),
                    Paragraph(Text("Remark 23 specifies uniform sampling of invertible structure matrices in a fixed natural basis. "
                        + "The columns of A are the basis squares and span the product space. "
                        + "The nonzero idempotents are precisely the nonzero vectors x whose coordinatewise square, multiplied by A, equals x. "
                        + "The comparison space is the set of all permutations of 2^n minus one letters. "
                        + "Each mass divides the cardinality of the event where the count is k by the cardinality of its sample space."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("result"), DeclarationHandle.Create(Prefix + "result"),
                H("Failure of the distribution claim"), StatementSource.FromAuthor(Disp(Seq(Neg, Sp, Name("claim")))),
                AssessedProvenance.FromRepo(Survey, Liu), Blocks(
                    Paragraph(Text("In characteristic two, coordinatewise squaring is additive. So the sum of two distinct nonzero fixed points "
                        + "is a third distinct nonzero fixed point. This is the obstruction behind Liu's Theorem 1.6(c), "
                        + "which shows that the whole idempotent set is a vector space over the two-element field.")),
                    Paragraph(Text("At dimension three and count two, the uniform matrix mass is zero at every positive power of two. "
                        + "A five-cycle in the seven-letter permutation space has exactly two fixed letters, so the target mass is positive. "
                        + "Half that mass is a positive tolerance violated at an order exceeding each proposed threshold.")),
                    Paragraph(Text("The refutation concerns the fixed-dimension distribution over all sufficiently large prime powers. "
                        + "The generic rational Galois-group assertion, prime-only and odd-characteristic limits, "
                        + "and the separately printed zero-count formula have distinct proof obligations."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("kmv-conjecture-2-finite-field-distribution"), ResolutionKind.Refuted))
        )));
}
