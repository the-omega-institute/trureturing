using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.BinomialBases;

internal sealed class SunDiagonalNondivisibilityDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/BinomialBases/SunDiagonalNondivisibility.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Combinatorics/heyuan2024binomialconjectures");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Every diagonal parameter k ≥ 3 has a positive binomial nondivisibility witness.",
        H("Sun’s diagonal binomial nondivisibility question"),
        Blocks(
            Describe.Lean(DescribeId.Create("sun-diagonal-nondivisibility-claim"),
                DeclarationHandle.Create(Prefix + "claim"), H("The positive-witness assertion"),
                StatementSource.FromAuthor(Disp(ClaimFormula())), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The remark after He and Yuan’s Theorem 1.9 asks for this witness for every integer k at least three. The function choose(a, b) denotes the binomial coefficient with upper index a and lower index b."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("sun-diagonal-nondivisibility-result"),
                DeclarationHandle.Create(Prefix + "result"), H("A positive witness for each parameter"),
                StatementSource.FromAuthor(Disp(ClaimFormula())), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Among the terms (k−1)t+1 with 1 ≤ t ≤ k+1, some prime p > k+1 occurs. Otherwise deleting an index of maximal valuation for each prime leaves a product that divides k! by the index differences and exceeds k! by comparison with the initial terms. The last term is k², so the prime occurs at some t ≤ k.")),
                    Paragraph(Text("For every positive multiple e of the totient of k−1, Euler’s theorem makes n=(pᵉ−1)/(k−1) a positive integer. The lowest base-p residues of kn and k(k−1)n sum to less than p. Their sum as integers is below pᵉ⁺¹, so Kummer’s formula gives at most e−1 carries. The divisor equals pᵉ, which proves nondivisibility. Taking e equal to the totient supplies the asserted witness."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("sun-diagonal-binomial-nondivisibility"),
                    ResolutionKind.Proved)))));

    private static Formula ClaimFormula()
    {
        var naturals = Seq(Mathbb, Grp(F.Id("N")));
        var k = F.Id("k");
        var n = F.Id("n");
        var step = new Formula.Binary(k, FormulaBinaryOperator.Subtract, D(1));
        var divisor = new Formula.Binary(
            new Formula.Binary(step, FormulaBinaryOperator.Multiply, n), FormulaBinaryOperator.Add, D(1));
        var top = new Formula.Binary(new Formula.Power(k, D(2)), FormulaBinaryOperator.Multiply, n);
        var bottom = new Formula.Binary(k, FormulaBinaryOperator.Multiply, n);
        var coefficient = new Formula.FunctionCall(FormulaIdentifier.Create("choose"), [top, bottom]);
        var divides = new Formula.Relation(divisor, FormulaRelationOperator.Divides, coefficient);
        var nondivisibility = new Formula.Not(Seq(Open, divides, Close));
        var positive = new Formula.Relation(D(0), FormulaRelationOperator.LessThan, n);
        var witness = new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create("n"), naturals,
            new Formula.Logic(positive, FormulaLogicOperator.And, nondivisibility));
        var admissible = new Formula.Relation(D(3), FormulaRelationOperator.LessThanOrEqual, k);
        return new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("k"), naturals,
            new Formula.Logic(admissible, FormulaLogicOperator.Implies, witness));
    }
}
