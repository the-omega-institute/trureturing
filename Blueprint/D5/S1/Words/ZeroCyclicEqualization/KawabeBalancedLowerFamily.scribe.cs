using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Words.ZeroCyclicEqualization;

internal sealed class KawabeBalancedLowerFamilyDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The explicit two-parameter word family has an exact integral minimum across all offset graphs.",
        H("Exact integral lower-family cost"),
        Blocks(
            Describe.Lean(DescribeId.Create("kawabe-balanced-lower-family-law"),
                DeclarationHandle.Create("D5/S1/Words/ZeroCyclicEqualization/KawabeBalancedLowerFamily.exact_minimum"),
                H("Exact integral lower-family cost"),
                StatementSource.FromAuthor(Disp(Seq(Seq(Open, Seq(Forall, Sp, F.Id("shift"), Comma, Sp, F.Id("f"), Comma, Sp, Seq(Open, Seq(Open, Seq(Seq(Open, new Formula.Apply(F.Id("Feasible"), [new Formula.Apply(F.Id("graph"), [F.Id("p"), F.Id("w"), F.Id("shift")]), new Formula.Apply(F.Id("offsetDemand"), [F.Id("p"), F.Id("w"), F.Id("shift")]), F.Id("f")]), Close), Sp, Implies, Sp, Seq(Open, Seq(Seq(Seq(Open, Seq(F.Id("p"), Sp, Minus, Sp, D(1)), Close), Sp, Cdot, Sp, Seq(Open, Seq(F.Id("w"), Sp, Minus, Sp, D(1)), Close)), Sp, Leq, Sp, new Formula.Apply(F.Id("cost"), [F.Id("f")])), Close)), Close), Close)), Close), Sp, Land, Sp, new Formula.Apply(F.Id("Feasible"), [new Formula.Apply(F.Id("graph"), [F.Id("p"), F.Id("w"), D(1)]), new Formula.Apply(F.Id("offsetDemand"), [F.Id("p"), F.Id("w"), D(1)]), new Formula.Apply(F.Id("attainingVector"), [F.Id("p"), F.Id("w")])]), Sp, Land, Sp, Seq(new Formula.Apply(F.Id("cost"), [new Formula.Apply(F.Id("attainingVector"), [F.Id("p"), F.Id("w")])]), Sp, Eq, Sp, Seq(Seq(Open, Seq(F.Id("p"), Sp, Minus, Sp, D(1)), Close), Sp, Cdot, Sp, Seq(Open, Seq(F.Id("w"), Sp, Minus, Sp, D(1)), Close))), Sp, Land, Sp, Seq(D(0), Sp, Lt, Sp, Seq(Seq(Open, Seq(F.Id("p"), Sp, Minus, Sp, D(1)), Close), Sp, Cdot, Sp, Seq(Open, Seq(F.Id("w"), Sp, Minus, Sp, D(1)), Close)))))),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/WordFactorizations/kawabe2026zerocyclicequalization")),
                Blocks(Paragraph(Text("Let p,w≥2 be the zero count and weight. The word pair is the family in Kawabe Lemma 6.1, with the first word consisting of p−1 zeros, one, zero, and w−1 ones, and the second of p zeros followed by w ones. The integral lower bound ranges over every natural shift and every integer flow on Fin (p+w) satisfying its aligned demand. The particular vector attainingVector is feasible for shift one and has the displayed positive cost. All products in the displayed flow law are computed over the integers."))),
                DescribeRole.Theorem))));
}
