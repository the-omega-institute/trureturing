using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hankel.ContinuousNarayana;

internal sealed class IntervalDefectsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Hankel/ContinuousNarayana/IntervalDefects";
    private static readonly LibraryNoteRef Zeng = LibraryNoteRef.Create("D5/L/Algebra/zeng2026continuous");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Telescoping against a leading reference expresses an interval continuant using strictly shorter suffixes.",
        H("Interval continuants and their defects"),
        Blocks(
            Definition("intervalContinuant", "Continuant from the right endpoint",
                "Write K(s,n) for the actual continuant on vertices [s,s + n) with real edge weights b. Then K(s,0) = 1, K(s,1) = 1 + X, and K(s,n + 2) = (1 + X)·K(s,n + 1) − X·C(b(s + n + 1))·K(s,n). Edge h joins h − 1 and h, and C embeds a real scalar as a constant polynomial."),
            Theorem("intervalContinuant_step_left", "Equivalent expansion from the left endpoint",
                "For every s and n, K(s,n + 2) = (1 + X)·K(s + 1,n + 1) − X·C(b(s + 1))·K(s + 2,n)."),
            Definition("leadingReference", "Leading reference continuant",
                "Write E(n) for the length-n interval continuant started at vertex zero using the reference weights a in place of b."),
            Theorem("leadingReference_step", "Leading reference recurrence",
                "For any real reference sequence a, E(n + 2) = (1 + X)·E(n + 1) − X·C(a(n + 1))·E(n)."),
            Theorem("intervalContinuant_telescope", "Telescoping against the reference",
                "For length n + 1 the continuant is E(n + 1) plus a sum over 0 ≤ i < n. Its summand is X·C(a(i + 1) − b(s + i + 1))·E(i)·K(s + i + 2,n − (i + 1)). The selected edge joins s + i and s + i + 1, so the remaining interval starts at s + i + 2. This is Zeng's Lemma 2.1 with the reference indices starting afresh at the left endpoint.",
                AssessedProvenance.FromLiterature(Zeng)))));

    private static DocumentBlock Definition(string declaration, string title, string statement) =>
        DescribeDeclaration(declaration, title, statement, DescribeRole.Definition, null);

    private static DocumentBlock Theorem(string declaration, string title, string statement,
        AssessedProvenance? provenance = null) =>
        DescribeDeclaration(declaration, title, statement, DescribeRole.Theorem, provenance);

    private static DocumentBlock DescribeDeclaration(string declaration, string title, string statement,
        DescribeRole role, AssessedProvenance? provenance) =>
        Describe.Lean(DescribeId.Create("continuous-narayana-interval-" + declaration.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Module + "." + declaration), H(title), StatementSource.WithoutFormula(),
            provenance ?? AssessedProvenance.FromRepo(Zeng), Blocks(Paragraph(Text(statement))), role);
}
