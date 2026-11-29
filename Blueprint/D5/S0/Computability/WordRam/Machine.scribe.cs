using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Computability.WordRam;

internal sealed class WordRamMachineDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/Computability/lax2026wordram");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The word RAM", H("The word RAM"), Blocks(
            Describe.Lean(DescribeId.Create("word-ram-instr"),
                DeclarationHandle.Create("D5/S0/Computability/WordRam/Machine.Instr"),
                H("Instructions"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source), Blocks(Paragraph(Text(
                    "Instructions set, load and store words; perform arithmetic and bitwise operations; jump; read or write a tape; or halt. Register operands are reduced modulo two to the word length. Jump targets are natural program addresses."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("word-ram-program"),
                DeclarationHandle.Create("D5/S0/Computability/WordRam/Machine.Program"),
                H("Programs"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source), Blocks(Paragraph(Text(
                    "A program is a finite list of instructions, numbered from zero."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("word-ram-state"),
                DeclarationHandle.Create("D5/S0/Computability/WordRam/Machine.State"),
                H("States"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source), Blocks(Paragraph(Text(
                    "A state records a natural program counter, a memory function from naturals to naturals, the unread input tape and the written output tape. The initial memory is zero. Memory addresses are reduced when used."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("word-ram-setcell"),
                DeclarationHandle.Create("D5/S0/Computability/WordRam/Machine.setCell"),
                H("Word updates"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source), Blocks(Paragraph(Text(
                    "For every word length w, memory m, address a and value v, setCell writes v modulo two to the w at address a modulo two to the w and preserves every other memory cell."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("word-ram-effect"),
                DeclarationHandle.Create("D5/S0/Computability/WordRam/Machine.effect"),
                H("One instruction"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source), Blocks(Paragraph(Text(
                    "The instruction effect produces an optional successor state. Produced memory and output values are reduced modulo two to the word length. Subtraction is truncated at zero and division by zero is zero. Halt and a read from an empty tape have no successor."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("word-ram-step"),
                DeclarationHandle.Create("D5/S0/Computability/WordRam/Machine.step"),
                H("Fetch and execute"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source), Blocks(Paragraph(Text(
                    "A step fetches the instruction at the natural program counter and applies its effect. An address beyond the finite program has no successor."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("word-ram-run"),
                DeclarationHandle.Create("D5/S0/Computability/WordRam/Machine.run"),
                H("Exact successful transitions"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source), Blocks(Paragraph(Text(
                    "For any word length w and program p, run(w,p,t,s) is the optional state after t successive transitions starting from s. Zero transitions return s. A failed step yields no result for every positive remaining count."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("word-ram-initstate"),
                DeclarationHandle.Create("D5/S0/Computability/WordRam/Machine.initState"),
                H("The initial state"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source), Blocks(Paragraph(Text(
                    "The initial state has program counter zero, zero memory, the supplied input tape and an empty output tape. No length prefix is inserted by this definition."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("word-ram-runsto"),
                DeclarationHandle.Create("D5/S0/Computability/WordRam/Machine.RunsTo"),
                H("Halting and output"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source), Blocks(Paragraph(Text(
                    "RunsTo(w,p,x,y,t) means that exactly t successful transitions from the initial state on x reach a state with output tape y whose next step has no successor. The halt instruction has no successful transition and adds no unit to this count."))), DescribeRole.Definition))));
}
