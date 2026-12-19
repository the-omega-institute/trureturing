using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Words.ZeroCyclicEqualization;

internal sealed class KawabeCostDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The minimum of a natural-cost predicate has a finite value exactly when that value is attained and least.",
        H("The least cost and its attainment"),
        Blocks(
            Describe.Lean(DescribeId.Create("kawabe-cost-law"),
                DeclarationHandle.Create("D5/S1/Words/ZeroCyclicEqualization/KawabeCost.minimumCost_eq_coe_iff"),
                H("The least cost and its attainment"),
                StatementSource.FromAuthor(Disp(Seq(Seq(Open, Seq(new Formula.Apply(F.Id("minimumCost"), [F.Id("P")]), Sp, Eq, Sp, F.Id("c")), Close), Sp, Iff, Sp, Seq(Open, Seq(new Formula.Apply(F.Id("P"), [F.Id("c")]), Sp, Land, Sp, Seq(Open, Seq(Forall, Sp, F.Id("d"), Comma, Sp, Seq(Open, Seq(Open, Seq(Seq(Open, new Formula.Apply(F.Id("P"), [F.Id("d")]), Close), Sp, Implies, Sp, Seq(Open, Seq(F.Id("c"), Sp, Leq, Sp, F.Id("d")), Close)), Close), Close)), Close)), Close)))),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/WordFactorizations/kawabe2026zerocyclicequalization")),
                Blocks(Paragraph(Text("Let P be a predicate on the natural numbers and c a natural number. The minimum cost is valued in WithTop of the naturals, using infinity when no cost is feasible. The left-hand c is coerced into that carrier, and d ranges over natural numbers. Applying this fact to the feasible common insertion costs gives a literal attaining vector."))),
                DescribeRole.Theorem))));
}
