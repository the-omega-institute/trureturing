using StrataLint.Engine;
using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Recurrence.SlowRecurrence;

internal sealed class SeedClassesDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S1/Recurrence/SlowRecurrence/SeedClasses";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Recurrence/aliabadi2026slowrecurrences");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module, "Bounded seeds are classified by the index modulo four.", "external-open-problem-resolution",
            Anchor.ParseCanonical("lit/aliabadi2026slowrecurrences")),
        H("Stable winning classes of recurrence seeds"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("capital-m"),
                DeclarationHandle.Create(Module + ".M"),
                H("M"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Supporting declaration for the proof of the full critical-set count."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("residue"),
                DeclarationHandle.Create(Module + ".residue"),
                H("residue"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Supporting declaration for the proof of the full critical-set count."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("qwinner-at"),
                DeclarationHandle.Create(Module + ".QWinnerAt"),
                H("QWinnerAt"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Supporting declaration for the proof of the full critical-set count."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("q-winner-at-iff-max-compare"),
                DeclarationHandle.Create(Module + ".qWinnerAt_iff_max_compare"),
                H("Comparison of maximum indices"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A winner at t has Q maximum t+1 and P maximum at most t+1, so equality is included."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("seed-value"),
                DeclarationHandle.Create(Module + ".seedValue"),
                H("seedValue"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Supporting declaration for the proof of the full critical-set count."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("winning-values"),
                DeclarationHandle.Create(Module + ".winningValues"),
                H("winningValues"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Supporting declaration for the proof of the full critical-set count."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("capital-w"),
                DeclarationHandle.Create(Module + ".W"),
                H("W"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Supporting declaration for the proof of the full critical-set count."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("mem-winning-seeds"),
                DeclarationHandle.Create(Module + ".mem_winningSeeds"),
                H("Winning seed test"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Membership unpacks the positive seed sum, the legal first-seed interval, and the residue comparison."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mem-winning-values"),
                DeclarationHandle.Create(Module + ".mem_winningValues"),
                H("Exact critical values at a stable index"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("At t at least eight the winners with Q maximum t+1 are exactly the values in the finite set of winning seeds."))),
                DescribeRole.Theorem))));
}
