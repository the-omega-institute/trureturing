using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.NS1;

internal sealed class MachineDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Sum machines", H("Sum machines"),
        Blocks(
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/NS1/Machine.run_det"),
                H("run_det"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("Data are binary trees. A program is a formula of a small functional language; it is applied to a tree. A formula may guess a bit, reject, multiply the weight of the run by a fixed constant `θ` of the ring `A` (named by a list of bits), or by a constant that is *only named* (`mul`); the names are kept in the *bill* of the run. `run a b` applies the program that is the value of `a` to the value of `b`. Every step costs 1. `Ev θ F x l`: all runs of the formula `F` at the tree `x` stop, and `l` is the list of the accepting runs.")))))));
}
