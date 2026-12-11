using static StrataLint.Scribe.DefinitionDsl;
using StrataLint.Scribe;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Dynamics.CompleteGraphProducts;

internal sealed class FourFactorReductionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Dynamics/CompleteGraphProducts/FourFactorReduction";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Four complete graph factors admit a split recurrence and bounded reduction.",
        H("Four-factor adjacency and finite reduction"),
        Blocks(
            Paragraph(Text("All orders are shifted by one, so a represents K_(a+1). The direct return amplitude splits along the last factor into the triple spectrum at time d times t and the triple spectrum at time minus t with weight d, divided by d+1. The reverse triangle inequality gives both the signed dominance floor and the recurrence floor. Under the mixed-pair floor hypothesis, a direct return zero for shifted orders 2 ≤ a ≤ b ≤ c ≤ d implies a ≤ 5, b ≤ 9 and c ≤ 30. The two exceptional pairs require a floor of 1/9. With the additional triple-floor evidence, the rational bound caps the fourth shifted order at d ≤ 1010. The table entries specify analytic inequalities for the triple spectrum.")),
            Paragraph(Text("For shifted orders a,b,c,d, let H(a,b,c,d) mean 2 ≤ a ≤ b ≤ c ≤ d, V denote the corresponding vertex set, A the direct return amplitude and R(a,b,c,d) the finite admissibility predicate. M is MixedPairFloor and T is TripleFloorEvidence. The predicate R includes the four cutoffs, the numeric dominance constraint and the rational selected floor constraint d L ≤ 1.")),
            Describe.Lean(
                DescribeId.Create("four-zero-admissible"),
                DeclarationHandle.Create(Module + ".four_zero_admissible"),
                H("Finite admissibility"),
                StatementSource.FromAuthor(F.Disp(F.Seq(QOrders(), F.Sp, Par(F.Seq(F.Id("M"), F.Sp, F.Land, F.Sp, F.Id("T"), F.Sp, F.Land, F.Sp, Orders("H"))), F.Sp, F.Rightarrow, F.Sp, AtVertices(), F.Sp, AtTimes(), F.Sp, Call("A", F.Id("a"), F.Id("b"), F.Id("c"), F.Id("d"), F.Id("u"), F.Id("t")), F.Sp, F.Eq, F.Sp, F.D(0), F.Sp, F.Rightarrow, F.Sp, Orders("R")))),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/CayleyGrowth/meaghermonterdenguyen2026sedentary")),
                Blocks(Paragraph(Text("The statement uses the hypotheses and conventions above."))),
                DescribeRole.Theorem))));

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);
    private static Formula AtTimes() => F.Seq(F.Forall, F.Sp, F.Id("t"), F.Sp,
        F.InMacro, F.Sp, F.Seq(F.Mathbb, F.Grp(F.Id("R"))), F.Comma);
    private static Formula QOrders() => F.Seq(F.Forall, F.Sp,
        F.Id("a"), F.Comma, F.Id("b"), F.Comma, F.Id("c"), F.Comma, F.Id("d"), F.Sp,
        F.InMacro, F.Sp, F.Seq(F.Mathbb, F.Grp(F.Id("N"))), F.Comma);
    private static Formula Orders(string name) => Call(name, F.Id("a"), F.Id("b"), F.Id("c"), F.Id("d"));
    private static Formula Par(Formula value) => F.Seq(F.Open, value, F.Close);
    private static Formula AtVertices() => F.Seq(F.Forall, F.Sp, F.Id("u"),
        F.Sp, F.InMacro, F.Sp, Orders("V"), F.Comma);
}
