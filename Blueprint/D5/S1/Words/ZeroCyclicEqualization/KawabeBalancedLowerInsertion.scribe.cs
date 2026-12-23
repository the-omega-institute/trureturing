using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Words.ZeroCyclicEqualization;

internal sealed class KawabeBalancedLowerInsertionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A balanced pair attains the quadratic quarter-square bound for every length at least four.",
        H("Literal balanced lower family"),
        Blocks(
            Describe.Lean(DescribeId.Create("kawabe-balanced-lower-insertion-law"),
                DeclarationHandle.Create("D5/S1/Words/ZeroCyclicEqualization/KawabeBalancedLowerInsertion.balanced_lower"),
                H("Literal balanced lower family"),
                StatementSource.FromAuthor(Disp(Seq(Open, Seq(Exists, Sp, F.Id("u"), Comma, Sp, F.Id("v"), Comma, Sp, Seq(Open, Seq(Seq(new Formula.Apply(F.Id("weight"), [F.Id("u")]), Sp, Eq, Sp, F.Id("w")), Sp, Land, Sp, Seq(new Formula.Apply(F.Id("weight"), [F.Id("v")]), Sp, Eq, Sp, F.Id("w")), Sp, Land, Sp, Seq(new Formula.Apply(F.Id("zeroCyclicCost"), [F.Id("u"), F.Id("v")]), Sp, Eq, Sp, new Formula.Floor(new Formula.Fraction(new Formula.Power(Seq(Open, Seq(F.Id("n"), Sp, Minus, Sp, D(2)), Close), D(2)), D(4)))), Sp, Land, Sp, Seq(D(0), Sp, Lt, Sp, new Formula.Floor(new Formula.Fraction(new Formula.Power(Seq(Open, Seq(F.Id("n"), Sp, Minus, Sp, D(2)), Close), D(2)), D(4))))), Close)), Close))),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/WordFactorizations/kawabe2026zerocyclicequalization")),
                Blocks(Paragraph(Text("Let n≥4, p be natural division of n by two, and w=n−p. The existentially quantified words belong to Fin n → Bool. The cost is the minimum over actual common zero insertion vectors and cyclic rotations of their expanded words. The cost value on the right is the natural quarter-square quantity coerced into WithTop of the naturals. It is positive. The attaining integral vector translates to a literal insertion vector and the flow inequality holds for every feasible common vector."))),
                DescribeRole.Theorem))));
}
