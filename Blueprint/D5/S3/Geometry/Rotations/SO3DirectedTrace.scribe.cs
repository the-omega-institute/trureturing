using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Rotations;

internal sealed class SO3DirectedTraceDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Geometry/Rotations/SO3DirectedTrace";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Directed entries of a real rotation control its trace.",
        H("Trace bounds from a directed row and column"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("rotation-trace-directed-squares"),
                DeclarationHandle.Create(Owner + ".trace_le_of_directed_sq"),
                H("A rotation trace bound from symmetric and skew parts"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Remove the pivot entry from the first row and column. Bound their symmetric " +
                    "half-sum norm below by a positive u and their skew half-difference norm above " +
                    "by the absolute value of v. For a nonnegative w with w squared at least one " +
                    "minus u squared, set q to half of one plus w times the square of v over u. " +
                    "The trace of the special orthogonal matrix is at most (3q − 1)/(1 + q)."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("orthogonal-polar-trace-error"),
                DeclarationHandle.Create(Owner + ".abs_trace_ge_of_polar_error"),
                H("The absolute trace bound transfers through a polar error"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Use the same directed square bounds for an orthogonal matrix O. " +
                    "If the trace of M differs from the trace of O by at most e in absolute value, " +
                    "the absolute trace of M is at least (1 − 3q)/(1 + q) − e. Multiplication by the " +
                    "determinant of O makes the factor special orthogonal and preserves the " +
                    "directed squares and absolute trace."))),
                DescribeRole.Theorem))));
}
