using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonFixedSource;

internal sealed class TwoBlockObstructionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The four possible two-block quotient types rule out fixed-source spanning from order ten.",
        H("Two-block obstruction for fixed-source spanning"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("fixed-source-nonexistence-from-ten"),
                DeclarationHandle.Create(
                    "D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonFixedSource/TwoBlockObstruction.not_hasSpanningFamily_of_ten_le"),
                H("Fixed-source spanning is impossible from order ten"),
                StatementSource.FromAuthor(Disp(Seq(
                    D(1, 0), Sp, Le, Sp, F.Id("n"), Sp, Longrightarrow, Sp, Neg, Sp,
                    new Formula.Apply(Seq(Operatorname, Grp(F.Id("HasSpanningFamily"))), [F.Id("G")])))),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Algebra/linpierson2025distinguishability")),
                Blocks(
                    Paragraph(Text("An isolated vertex gives a common first power-sum factor. For a source without isolates, each two-block fiber quotient has no isolates.")),
                    Paragraph(Text("Each quotient has an edge between the blocks and zero, one, or two loops, or it has a loop on each block and no edge between them. For each quotient type the number of injective homomorphisms into a target multiplies one fixed vector of source partition counts.")),
                    Paragraph(Text("Project onto the five partitions with parts i and n minus i for i from one to five. They are distinct when n is at least ten. The projected target rows lie in the span of four vectors, whereas the full coordinate space projects onto all five coordinates."))),
                DescribeRole.Theorem)),
        []));
}
