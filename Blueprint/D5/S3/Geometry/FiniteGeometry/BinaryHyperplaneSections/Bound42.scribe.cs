using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.FiniteGeometry.BinaryHyperplaneSections;

internal sealed class BinarySectionBound42Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/Bound42.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/kurz2026alphapoints");
    private static readonly LibraryNoteRef PriorBound =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/codexzakharov2026nonfocal");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The 42-point bound for abstract binary sections.",
        H("The 42-point bound for abstract binary sections"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("bound42-abstract-section-bound42"), DeclarationHandle.Create(Prefix + "abstract_section_bound42"),
                H("At least 42 nonfocal points"), StatementSource.FromAuthor(Disp(BoundStatement())),
                AssessedProvenance.FromRepo(Source, PriorBound),
                Blocks(Paragraph(Text("Every abstract six-dimensional binary section has at least 42 nonfocal points. A hypothetical equality at 41 forces a beta-flat with nine nonfocal points. The quadratic-refinement and quotient-direction arguments force the trace trade to be empty. In this case each of the 32 exterior points misses at least two radical pairs, so there are at least 64 incidences. At most four wholly nonfocal pairs can each account for at most eight incidences, giving at most 32."))),
                DescribeRole.Theorem))));

    private static Formula Named(string name) => Seq(Operatorname, Grp(FormulaDsl.Id(name)));
    private static Formula App(string name, params Formula[] args) => new Formula.Apply(Named(name), [.. args]);
    private static Formula Paren(Formula f) => Seq(Left, Open, f, Right, Close);
    private static Formula For(Formula variable, Formula type, Formula body) =>
        Seq(Forall, Sp, Paren(Seq(variable, Sp, Colon, Sp, type)), Comma, Sp, body);
    private static Formula Instance(string name, params Formula[] args) =>
        Seq(OpenBracket, App(name, args), CloseBracket);

    private static Formula BoundStatement()
    {
        Formula v = FormulaDsl.Id("V");
        Formula k = FormulaDsl.Id("K");
        Formula b = App("ZMod", D(2));
        Formula inequality = Seq(D(4, 2), Sp, Le, App("card", App("nonfocal", k)));
        Formula dimension = Seq(App("finrank", b, v), Sp, Eq, Sp, D(6));
        return For(v, Named("Type"), Seq(Instance("AddCommGroup", v), Sp,
            Instance("Module", b, v), Sp, Instance("Fintype", v), Sp,
            dimension, Sp, Rightarrow, Sp, For(k, App("Section", v), inequality)));
    }
}
