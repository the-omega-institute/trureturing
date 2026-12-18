using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.ProjectiveTwist;

internal sealed class LatitudeQuotientThresholdDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A sharp quotient threshold along the four-record source latitude",
        H("A sharp quotient threshold along the four-record source latitude"), Blocks(
            Describe.Lean(DescribeId.Create("rt-latitude-quotient-lower"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/LatitudeQuotientThreshold.lower"),
                H("One exact dual works over the entire latitude interval"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For the Fourier simplex of the companion quotient, the source weight is a variable rather than the benchmark weight 1/4. Weighted phase feasibility gives an exact rational-function lower bound on the interval from 1/5 to 1/4."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("rt-latitude-quotient-attains"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/LatitudeQuotientThreshold.attains"),
                H("The three-mode quotient witness attains the bound"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The explicit Fourier witness has three positive modes and one zero mode. This is an attainment result for the quotient relaxation, not a physical two-spinor companion or full RT tester. Matrix-level cyclic averaging and the actual source assembly are written separately."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("rt-latitude-equality-sectors"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/LatitudeQuotientThreshold.equality_forces_sectors"),
                H("Equality forces the absent and nonpreferred sectors"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Strict positivity of the dual coefficients forces equality in three phase constraints and zero mass in the omitted quotient mode."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("rt-latitude-subquarter"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/LatitudeQuotientThreshold.extended_subquarter"),
                H("Subquarter feasibility is excluded from latitude 3/14 through 1/4"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A positive Bernstein coefficient certificate is used on the whole closed interval. The exact algebraic crossing and matrix scope are discussed in the research derivation."))), DescribeRole.Theorem))));
}
