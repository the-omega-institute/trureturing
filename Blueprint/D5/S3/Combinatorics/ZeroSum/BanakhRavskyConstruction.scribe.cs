using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.ZeroSum;

internal sealed class BanakhRavskyConstructionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/ZeroSum/BanakhRavskyConstruction";
    private static LibraryNoteRef Source =>
        LibraryNoteRef.Create("D5/L/Algebra/banakhravsky2019zerosum");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact minimum zero-sum size in the power-of-two counterexample family.",
        H("Zero-sum subsets of a power-of-two construction"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("decomposable"), DeclarationHandle.Create(Module + ".Decomposable"),
                H("Decomposable finite sets"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "A decomposable finite set is nonempty and contains two summands for each element. The summands can coincide.")))),
            Describe.Lean(
                DescribeId.Create("z"), DeclarationHandle.Create(Module + ".z"),
                H("Least zero-sum size"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "Take the minimum of the cardinalities of the nonempty zero-sum subsets and the fallback cardinality of the ambient set plus one.")))),
            Describe.Lean(
                DescribeId.Create("int-to-real"), DeclarationHandle.Create(Module + ".intToReal"),
                H("Integer inclusion"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "The integer-to-real inclusion is injective and preserves addition.")))),
            Describe.Lean(
                DescribeId.Create("a"), DeclarationHandle.Create(Module + ".A"),
                H("The integer construction"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "For h equal to two to the power k, take the powers of two through h, the three negatives −4h, −3h and −2h, and the three positives 4h + 1, 5h + 1 and 6h + 1.")))),
            Describe.Lean(
                DescribeId.Create("a-real"), DeclarationHandle.Create(Module + ".AReal"),
                H("The real construction"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "Take the image of the integer construction under the integer inclusion.")))),
            Describe.Lean(
                DescribeId.Create("construction"), DeclarationHandle.Create(Module + ".construction"),
                H("Exact minimum for the power-of-two family"),
                StatementSource.FromAuthor(Disp(Construction())), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "For every natural k, the decomposition identities stay inside the set. At k = 0, the exceptional power 1 decomposes as 5 + (−4). The powers of two below h sum to h − 1. Every nonempty zero-sum subset must use exactly one of the three largest positives. Its offset one forces the sum of the selected lower powers to be h − 1 modulo h, so all k lower powers occur. The largest positive chosen requires at least two negatives. Taking 4h + 1 with −3h, −2h and the lower powers attains the bound. Integer casting preserves decomposition, cardinality and zero-sum subsets."))),
                DescribeRole.Theorem))));

    private static Formula Construction()
    {
        var k = F.Id("k");
        return Seq(Forall, Sp, Open, k, Colon, Mathbb, Grp(F.Id("N")), Close, Comma, Sp,
            Facts(Call("A", k), k), Land, Sp, Facts(Call("AReal", k), k));
    }

    private static Formula Facts(Formula set, Formula k) =>
        Seq(Open, Call("Decomposable", set), Land, Sp,
            new Formula.Norm(set), Eq, k, Plus, D(7), Land, Sp,
            Call("z", set), Eq, k, Plus, D(3), Close);

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);
}
