using static StrataLint.Scribe.FormulaDsl;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Partitions.OddBlocks;

internal sealed class FiberBijectionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Partitions/OddBlocks/FiberBijection";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Algebra/ehrenborghapphedmarkhettle2017boxpolynomials");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module, "Two-label deletion gives the bit-decorated odd-block bijection.",
            "external-open-problem-resolution"),
        H("The bit-decorated bijection for Question 9.4"),
        Blocks(
            Entry("q94Equiv", "The corrected partition bijection",
                "The two-singleton branch appends a record after recursion. The other branches append two ordinary letters and their bits, using the order of the remaining blocks by minimum. The reverse map uses the empty final segment to select singleton insertion. A nonempty even final segment supplies two letters and two bits for deletion in the target and ordered insertion in the source.",
                DescribeRole.Definition),
            Entry("q94_even_tail", "Uniform fibers over the corrected target",
                "Projecting the bijection to its partition coordinate leaves one free bit at each of the m excess positions. At m = 0 the discrete partition corresponds to the empty bit string. At r = 0 and m > 0 both partition carriers are empty. For odd m the corrected target and source are both empty.",
                DescribeRole.Theorem)
        ), []));

    private static DocumentBlock Entry(string name, string title, string prose, DescribeRole role,
        OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create("odd-blocks-" + name.ToLowerInvariant().Replace('_', '-')),
            DeclarationHandle.Create(Module + "." + name), H(title), Statement(name),
            AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text(prose))), role,
            openProblemResolutionClaim: resolution);

    private static StatementSource Statement(string name)
    {
        var m = V("m");
        var r = V("r");
        var p = V("P");
        var f = V("f");
        var bits = Seq(Open, Call("Fin", m), Sp, To, Sp, V("Bool"), Close);
        Formula? formula = name switch
        {
            "q94Equiv" => Seq(Call("Source", m, r), Sp, Equiv, Sp, Call("Target", m, r), Sp, Times, Sp, bits),
            "q94_even_tail" => Seq(Exists, Sp, f, Colon, Sp, Call("Source", m, r), Sp, To, Sp, Call("Target", m, r), Comma, Sp, Forall, Sp, p, Colon, Sp, Call("Target", m, r), Comma, Sp, Equal(Call("card", Call("fiber", f, p)), new Formula.Power(D(2), m))),
            _ => null
        };
        return formula is null ? StatementSource.WithoutFormula() : StatementSource.FromAuthor(Disp(formula));
    }

    private static Formula V(string name) => StrataLint.Scribe.FormulaDsl.Id(name);
}
