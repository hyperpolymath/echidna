// SPDX-FileCopyrightText: 2025 ECHIDNA Project Team
// SPDX-License-Identifier: MPL-2.0

//! Output formatting module for CLI
//!
//! Provides JSON and pretty-printed text output with colors

use anyhow::Result;
use colored::Colorize;
use serde::Serialize;
use std::fmt::Display;
use std::str::FromStr;

/// Output format options
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum OutputFormat {
    Text,
    Json,
}

impl FromStr for OutputFormat {
    type Err = anyhow::Error;

    fn from_str(s: &str) -> Result<Self> {
        match s.to_lowercase().as_str() {
            "text" => Ok(OutputFormat::Text),
            "json" => Ok(OutputFormat::Json),
            _ => Err(anyhow::anyhow!(
                "Invalid output format: {}. Must be 'text' or 'json'",
                s
            )),
        }
    }
}

impl Display for OutputFormat {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            OutputFormat::Text => write!(f, "text"),
            OutputFormat::Json => write!(f, "json"),
        }
    }
}

/// Output formatter for different output formats
pub struct OutputFormatter {
    format: OutputFormat,
}

impl OutputFormatter {
    pub fn new(format: OutputFormat) -> Self {
        Self { format }
    }

    /// Whether output is machine-readable JSON (`--format json`).
    pub fn is_json(&self) -> bool {
        matches!(self.format, OutputFormat::Json)
    }

    /// Output a success message
    pub fn success(&self, message: &str) -> Result<()> {
        match self.format {
            OutputFormat::Text => {
                println!("{}", message.green().bold());
            },
            OutputFormat::Json => {
                self.output_json(&JsonMessage {
                    level: "success",
                    message,
                })?;
            },
        }
        Ok(())
    }

    /// Output an error message
    pub fn error(&self, message: &str) -> Result<()> {
        match self.format {
            OutputFormat::Text => {
                eprintln!("{}", message.red().bold());
            },
            OutputFormat::Json => {
                self.output_json(&JsonMessage {
                    level: "error",
                    message,
                })?;
            },
        }
        Ok(())
    }

    /// Output a warning message
    pub fn warning(&self, message: &str) -> Result<()> {
        match self.format {
            OutputFormat::Text => {
                println!("{}", message.yellow());
            },
            OutputFormat::Json => {
                self.output_json(&JsonMessage {
                    level: "warning",
                    message,
                })?;
            },
        }
        Ok(())
    }

    /// Output an info message
    pub fn info(&self, message: &str) -> Result<()> {
        match self.format {
            OutputFormat::Text => {
                println!("{}", message);
            },
            OutputFormat::Json => {
                self.output_json(&JsonMessage {
                    level: "info",
                    message,
                })?;
            },
        }
        Ok(())
    }

    /// Output a section header
    pub fn header(&self, title: &str) -> Result<()> {
        match self.format {
            OutputFormat::Text => {
                println!("\n{}", title.bold().underline());
                println!("{}", "=".repeat(title.len()));
            },
            OutputFormat::Json => {
                self.output_json(&JsonMessage {
                    level: "header",
                    message: title,
                })?;
            },
        }
        Ok(())
    }

    /// Output a section title
    pub fn section(&self, title: &str) -> Result<()> {
        match self.format {
            OutputFormat::Text => {
                println!("\n{}", title.cyan().bold());
            },
            OutputFormat::Json => {
                self.output_json(&JsonMessage {
                    level: "section",
                    message: title,
                })?;
            },
        }
        Ok(())
    }

    /// Output a result item
    pub fn result(&self, item: &str) -> Result<()> {
        match self.format {
            OutputFormat::Text => {
                println!("{}", item);
            },
            OutputFormat::Json => {
                self.output_json(&JsonMessage {
                    level: "result",
                    message: item,
                })?;
            },
        }
        Ok(())
    }

    /// Output JSON
    fn output_json<T: Serialize>(&self, data: &T) -> Result<()> {
        let json = serde_json::to_string_pretty(data)?;
        println!("{}", json);
        Ok(())
    }
}

#[derive(Serialize)]
struct JsonMessage<'a> {
    level: &'a str,
    message: &'a str,
}
