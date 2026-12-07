using StrataLint.Engine;
using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Recurrence.SlowRecurrence;

internal sealed class CriticalSetDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S1/Recurrence/SlowRecurrence/CriticalSet";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Recurrence/aliabadi2026slowrecurrences");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module, "Logarithmic asymptotics for Aliabadi’s full critical set.", "external-open-problem-resolution",
            Anchor.ParseCanonical("lit/aliabadi2026slowrecurrences")),
        H("Aliabadi’s full critical-set asymptotics"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("window"),
                DeclarationHandle.Create(Module + ".window"),
                H("Counting window"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Filter the natural interval from one through the natural floor of a real cutoff by membership in the specified set."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("residue-multiplier"),
                DeclarationHandle.Create(Module + ".residueMultiplier"),
                H("Four residue multipliers"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("In residue order 0, 1, 2, 3 the integer multipliers are (m+1)(1−m²), 1−m², m²+1, and (m+1)²."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("wins"),
                DeclarationHandle.Create(Module + ".wins"),
                H("Winning seed sums"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Multiply the nonnegative residue of the multiplier times the seed sum modulo m(m²+1) by m. A seed sum wins when this is at least the seed sum times (m+1)²."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("wins-decidable"),
                DeclarationHandle.Create(Module + ".winsDecidable"),
                H("winsDecidable"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Supporting declaration for the proof of the full critical-set count."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("winner-weight"),
                DeclarationHandle.Create(Module + ".winnerWeight"),
                H("Weight of one residue class"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Sum c−1 over winning sums c in the interval from two through m²+1. The summand counts the ordered positive pairs with sum c."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("distinguished-weight"),
                DeclarationHandle.Create(Module + ".distinguishedWeight"),
                H("Distinguished residue weight"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("There are three retained residues at m=3 and four at m at least four."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("critical-coefficient"),
                DeclarationHandle.Create(Module + ".criticalCoefficient"),
                H("Full leading coefficient"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Sum the winning weights over the four residues and divide by 8 log m."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("distinguished-coefficient"),
                DeclarationHandle.Create(Module + ".distinguishedCoefficient"),
                H("Distinguished leading coefficient"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Divide the distinguished residue weight by 8 log m."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("other-coefficient"),
                DeclarationHandle.Create(Module + ".otherCoefficient"),
                H("Non-distinguished leading coefficient"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Subtract the distinguished leading coefficient from the full leading coefficient."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("distinguished-values"),
                DeclarationHandle.Create(Module + ".distinguishedValues"),
                H("Distinguished values"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The distinguished set consists of the values from the seed pair (1,1) at indices t+1 for t at least two."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("q-natural"),
                DeclarationHandle.Create(Module + ".qNatural"),
                H("Natural Q-walk values"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The natural value is the integer Q-walk representation from the two given seeds, taken at index t+1."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("critical-set"),
                DeclarationHandle.Create(Module + ".criticalSet"),
                H("Critical set with ties"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("A natural number belongs when both walks have a maximum index and the Q maximum is at least the P maximum."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("critical-set-counts"),
                DeclarationHandle.Create(Module + ".criticalSet_counts"),
                H("Question 6.2 with bounded error"),
                StatementSource.FromAuthor(AuthorStatement()),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For fixed m ≥ 3, does there exist a constant Cₘ > 0 such that |I_{Tₘ}(Qₘ) ∩ [1,x]| = Cₘ log x + o(log x)? If so, determine Cₘ and describe the contribution from non-distinguished initial pairs. This is Question 6.2 on printed page 12. The coefficient is determined explicitly. For each fixed m, the full, distinguished and complementary counts all have bounded error as the real cutoff goes to positive infinity. The natural-number window counts distinct values and the critical set includes ties. The distinguished contribution is measured by intersecting the critical set with the (1,1) sequence."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("aliabadi-2026-slow-recurrence-question-6-2"),
                    ResolutionKind.Proved)))));

    private static Formula AuthorStatement()
    {
        Formula m = F.Id("m");
        Formula c = F.Id("C");
        Formula x = F.Id("x");
        Formula reals = Seq(Mathbb, Grp(F.Id("R")));
        Formula naturals = Seq(Mathbb, Grp(F.Id("N")));
        Formula critical = Call("criticalSet", m);
        Formula distinguished = Call("distinguishedValues", Call("qNatural", m));
        Formula both = Call("intersection", critical, distinguished);
        Formula other = Seq(critical, Sp, Setminus, Sp, distinguished);
        Formula fullCoefficient = Call("criticalCoefficient", m);
        Formula distinguishedCoefficient = Call("distinguishedCoefficient", m);
        Formula otherCoefficient = Call("otherCoefficient", m);
        Formula log = Seq(Log, Sp, x);
        Formula Count(Formula set) => Seq(Lvert, Call("window", set, x), Rvert);
        Formula Residual(Formula set, Formula coefficient) =>
            Subtract(Count(set), Multiply(coefficient, log));
        Formula Asymptotic(Formula set, Formula coefficient, string order, Formula scale) =>
            Equal(Seq(F.Id("fun"), Sp, x, Sp, Mapsto, Sp, Residual(set, coefficient)),
                Call(order, scale));
        Formula exists = new Formula.Bind(FormulaQuantifier.Exists,
            FormulaIdentifier.Create("C"), reals,
            Seq(Equal(c, fullCoefficient), Sp, Land, Sp, D(0), Lt, c, Sp, Land, Sp,
                Asymptotic(critical, c, "littleOAtTop", Seq(Open, F.Id("fun"), Sp, x, Sp, Mapsto, Sp, log, Close))));
        return Disp(new Formula.Bind(FormulaQuantifier.ForAll,
            FormulaIdentifier.Create("m"), naturals, Seq(
                D(3), Sp, Leq, Sp, m, Sp, Longrightarrow, Sp,
                Open, exists, Close, Sp, Land, Sp,
                Asymptotic(critical, fullCoefficient, "bigOAtTop", Seq(Open, F.Id("fun"), Sp, x, Sp, Mapsto, Sp, D(1), Close)), Sp, Land, Sp,
                Asymptotic(both, distinguishedCoefficient, "bigOAtTop", Seq(Open, F.Id("fun"), Sp, x, Sp, Mapsto, Sp, D(1), Close)), Sp, Land, Sp,
                Asymptotic(other, otherCoefficient, "bigOAtTop", Seq(Open, F.Id("fun"), Sp, x, Sp, Mapsto, Sp, D(1), Close)))));
    }
}
