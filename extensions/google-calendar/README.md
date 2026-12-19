# The Google Calendar extension

Google Calendar through kleis: the Calendar API v3 on `www.googleapis.com`, with any HTTP client
and no token — kleis attaches the account's. Every route is about one calendar, by the id in its
path, so a spec can confine an agent to a single calendar, and reading, creating, changing and
deleting events are separate operations. Nothing else on Google is routed: Gmail, Drive and every
other API on that host are refused, whatever a spec says.

| operation | requests | facts |
| --- | --- | --- |
| `list_calendars` | `GET /calendar/v3/users/me/calendarList[/{calendarId}]` | `calendar` for one entry |
| `read_settings` | `GET /calendar/v3/users/me/settings[/{setting}]` | |
| `read_events` | `GET /calendar/v3/calendars/{calendarId}`, `…/events`, `…/events/{eventId}`, `…/events/{eventId}/instances` | `calendar`, `event` |
| `insert_event` | `POST /calendar/v3/calendars/{calendarId}/events`, `…/events/quickAdd` | `calendar`, `attendee` |
| `update_event` | `PUT`, `PATCH /calendar/v3/calendars/{calendarId}/events/{eventId}` | `calendar`, `event`, `attendee` |
| `delete_event` | `DELETE /calendar/v3/calendars/{calendarId}/events/{eventId}` | `calendar`, `event` |

The groups are `read` (the first three) and `write` (the last three). The fields a spec can say
`where` of are `calendar` and `event` (one value each) and `attendee` (every attendee's address an
insert or update writes; `all`/`any`).

A calendar's id is as Google gives it: `primary` for the account's own calendar, an address for
another (`team@group.calendar.google.com`), percent-encoded or not — kleis decodes the path
before it matches. `primary` and the account's own address name the same calendar to Google but
are different ids to a spec, so a spec names the one its agent uses.

Refused, because no route matches: creating, clearing, sharing (ACL), subscribing to and deleting
calendars; moving an event to another calendar; importing events; push-notification channels
(`watch`, which would send changes to a URL of the caller's choosing); free/busy queries; the
batch endpoint; the discovery document (Google's Python client ships it, `static_discovery=True`
being the default).

## Google Meet links

A Meet link is asked for in the event itself, with `conferenceDataVersion=1` in the query:

```sh
curl -sS -X POST \
  'https://www.googleapis.com/calendar/v3/calendars/team@group.calendar.google.com/events?conferenceDataVersion=1&sendUpdates=all' \
  -H 'content-type: application/json' -d '{
    "summary": "Sync",
    "start": {"dateTime": "2031-03-04T10:00:00+01:00"},
    "end":   {"dateTime": "2031-03-04T11:00:00+01:00"},
    "attendees": [{"email": "someone@example.org"}],
    "conferenceData": {"createRequest": {
      "requestId": "sync-2031-03-04",
      "conferenceSolutionKey": {"type": "hangoutsMeet"}}}}'
```

The answer's `hangoutLink` (and `conferenceData.entryPoints`) is the link; while Google is still
creating it, `conferenceData.createRequest.status.statusCode` is `pending` and a `GET` of the
event a moment later has it. An existing event gets one by a `PATCH` of the same
`conferenceData`, again with `conferenceDataVersion=1`. `sendUpdates=all` has Google mail the
attendees an invitation; without it they are added silently.

## An account

The extension is enabled in `config.toml`, `extensions = ["google-calendar", …]`.

The credential is OAuth 2.0: a refresh token for the Google account, which kleis exchanges at
Google's token endpoint for an access token, kept until shortly before it expires and sent as
`Authorization: Bearer`. Declared, with its material in a file:

```toml
name        = "google-calendar/christian"
service     = "google-calendar"
provider    = "oauth2"
secret_file = "/run/secrets/kleis-google-calendar-christian"

[config]
token_endpoint = "https://oauth2.googleapis.com/token"
client_id      = "1234567890-abc.apps.googleusercontent.com"
```

The file is one line of JSON with the refresh token and the OAuth client's secret:

```json
{"refresh_token": "1//0g…", "client_secret": "GOCSPX-…"}
```

To get the refresh token: in the Google Cloud console, enable the Google Calendar API, configure
the OAuth consent screen and create an OAuth client (type *Desktop app*); then run the
authorization-code flow once as the account, with `access_type=offline` and `prompt=consent`
(so that Google returns a refresh token), asking for the scopes

- `https://www.googleapis.com/auth/calendar.events` — read and write events,
- `https://www.googleapis.com/auth/calendar.calendarlist.readonly` — list calendars,
- `https://www.googleapis.com/auth/calendar.settings.readonly` — read settings,

or `https://www.googleapis.com/auth/calendar` for all of them. A consent screen left in *Testing*
issues refresh tokens that expire after seven days; publish it (or make it *Internal* in a
Workspace organisation) for one that lasts. The narrower scopes are a second bound beside the
spec's: an access token granted only them can not touch calendars themselves, or mail, wherever
it is spent.

## A spec

Create, change and delete events — with Meet links — in one calendar only; read that calendar,
and list the account's calendars and settings (to find the calendar and its time zone):

```
spec secretary
  description "Keeps Christian's team calendar and schedules meetings with Google Meet links."
  max_ttl 24h

  account google-calendar/christian
    allow list_calendars, read_settings
    allow read_events, write where calendar is "team@group.calendar.google.com"
```

Reading or writing any other calendar, `primary` included, is refused, and so is everything else
on Google. To also bound whom an event invites:

```
    allow insert_event, update_event where calendar is "team@group.calendar.google.com" and attendee all ends_with "@merten.dev"
```

— `all` needs at least one attendee, so with it an event without attendees (or a `PATCH` that
does not touch them) is refused; such a line stands for its operations alone, and `delete_event`
and `read_events` go on lines of their own.

## Testing

`KleisTests/Specs.lean` (group "the google-calendar extension" and those after it) checks which
operation and facts each route gives, that every other Google API and the calendar-level
endpoints are matched by nothing, and decides the spec above against requests in and outside
its calendar.
